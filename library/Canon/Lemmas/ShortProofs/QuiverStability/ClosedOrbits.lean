/-
Maps between stable representations of a quiver and the closed orbits they give.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.UnitCombination
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The orbits of stable representations are closed

For `θ · d = 0` a nonzero map between two representations of the doubled quiver that are not
destabilised for `θ` is invertible.  The representations to which a given one has a nonzero map form
a Zariski closed set, so a representation that is not destabilised lies in the Zariski closure of
the orbit of another one only if it lies in this orbit.

## Main results

* `ShortProofs.QuiverStability.isUnit_of_intertwines`: nonzero maps are invertible.
* `ShortProofs.QuiverStability.eq_smul_one_of_intertwines`: endomorphisms are scalars.
* `ShortProofs.QuiverStability.exists_changeBasis_eq`: the orbits are closed.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup SourceTargetQuiver Matrix MvPolynomial

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [Fintype Q.I₀]

/-- **Schur's lemma**: a nonzero map between representations that are not destabilised is
invertible at every vertex. -/
theorem isUnit_of_intertwines {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {y y' : Q.Entry d → ℂ} (hy : ¬ IsDestabilised θ y) (hy' : ¬ IsDestabilised θ y')
    {φ : VertexMatrices Q d ℂ} (hφ : φ ≠ 0)
    (h : ∀ a, φ (Q.doubledSource a) * arrowMatrix y' a = arrowMatrix y a * φ (Q.doubledTarget a))
    (v : Q.I₀) : IsUnit (φ v) := by
  have hcomm : ∀ a u, (u ᵥ* arrowMatrix y a) ᵥ* φ (Q.doubledTarget a) =
      (u ᵥ* φ (Q.doubledSource a)) ᵥ* arrowMatrix y' a := fun a u => by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h]
  obtain ⟨w, hw⟩ : ∃ w, LinearMap.ker (Matrix.vecMulLinear (φ w)) ≠ ⊤ := by
    by_contra! hall
    refine hφ (funext fun v => Matrix.ext fun i j => ?_)
    have := congrFun (LinearMap.congr_fun (LinearMap.ker_eq_top.1 (hall v)) (Pi.single i 1)) j
    simpa using this
  have hker : ∀ v, LinearMap.ker (Matrix.vecMulLinear (φ v)) = ⊥ := by
    by_contra! hne
    obtain ⟨v, hv⟩ := hne
    have h₁ := (forall_subspace_iff θ y).2 hy (fun v => LinearMap.ker (Matrix.vecMulLinear (φ v)))
      (fun a u hu => by
        rw [LinearMap.mem_ker] at hu ⊢
        exact (hcomm a u).trans (by rw [show u ᵥ* φ _ = 0 from hu, Matrix.zero_vecMul]))
      ⟨v, hv⟩ ⟨w, hw⟩
    have h₂ := (forall_subspace_iff θ y').2 hy'
      (fun v => LinearMap.range (Matrix.vecMulLinear (φ v)))
      (fun a u hu => by
        obtain ⟨z, rfl⟩ := hu
        exact ⟨z ᵥ* arrowMatrix y a, hcomm a z⟩)
      ⟨w, fun hb => hw (LinearMap.ker_eq_top.2 (LinearMap.range_eq_bot.1 hb))⟩
      ⟨v, fun ht => hv (LinearMap.ker_eq_bot_iff_range_eq_top.2 ht)⟩
    have h₃ : ∀ v, (Module.finrank ℂ (LinearMap.range (Matrix.vecMulLinear (φ v))) : ℤ) +
        Module.finrank ℂ (LinearMap.ker (Matrix.vecMulLinear (φ v))) = d v := fun v => by
      have := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear (φ v))
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      exact_mod_cast this
    have h₄ := add_neg h₂ h₁
    rw [← Finset.sum_add_distrib] at h₄
    simp only [← mul_add, h₃, hθ, lt_self_iff_false] at h₄
  exact Matrix.vecMul_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 (hker v))

/-- **The endomorphisms of a representation that is not destabilised are scalars.** -/
theorem eq_smul_one_of_intertwines {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {y : Q.Entry d → ℂ} (hy : ¬ IsDestabilised θ y) {φ : VertexMatrices Q d ℂ}
    (h : ∀ a, φ (Q.doubledSource a) * arrowMatrix y a = arrowMatrix y a * φ (Q.doubledTarget a)) :
    ∃ c : ℂ, ∀ v, φ v = c • (1 : Matrix _ _ ℂ) := by
  by_cases hd : ∃ w, d w ≠ 0
  · obtain ⟨w, hw⟩ := hd
    have : NeZero (d w) := ⟨hw⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.vecMulLinear (φ w))
    obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
    refine ⟨c, fun v => ?_⟩
    by_contra hv
    have hunit := isUnit_of_intertwines hθ hy hy (φ := fun v => φ v - c • 1)
      (fun h0 => hv (sub_eq_zero.1 (congrFun h0 v))) (fun a => by
        simp [Matrix.sub_mul, Matrix.mul_sub, h]) w
    refine hu0 (Matrix.vecMul_injective_iff_isUnit.2 hunit ?_)
    change u ᵥ* (φ w - c • 1) = 0 ᵥ* (φ w - c • 1)
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.zero_vecMul]
    exact sub_eq_zero.2 (Module.End.mem_eigenspace_iff.1 hu)
  · push Not at hd
    exact ⟨0, fun v => Matrix.ext fun i => by have := hd v; exact (Fin.cast this i).elim0⟩

/-- The linear map whose kernel consists of the maps from the representation `y` to `z`. -/
def intertwining (y z : Q.Entry d → ℂ) : VertexMatrices Q d ℂ →ₗ[ℂ] Q.Entry d → ℂ where
  toFun φ e := (φ (Q.doubledSource e.1) * arrowMatrix z e.1 -
    arrowMatrix y e.1 * φ (Q.doubledTarget e.1)) e.2.1 e.2.2
  map_add' φ ψ := funext fun e => by
    simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply]
    ring
  map_smul' c φ := funext fun e => by
    simp [mul_sub]

omit [Fintype Q.I₀] in
theorem intertwining_apply (y z : Q.Entry d → ℂ) (φ : VertexMatrices Q d ℂ) (e : Q.Entry d) :
    intertwining y z φ e = ∑ k, φ (Q.doubledSource e.1) e.2.1 k * z ⟨e.1, (k, e.2.2)⟩ -
      (arrowMatrix y e.1 * φ (Q.doubledTarget e.1)) e.2.1 e.2.2 :=
  rfl

/-- The representations to which a given one has a nonzero map form a Zariski closed set. -/
theorem exists_polynomial_intertwining [Fintype Q.I₁] (y : Q.Entry d → ℂ)
    (P : (Q.Entry d → ℂ) →ₗ[ℂ] VertexMatrices Q d ℂ) :
    ∃ F : MvPolynomial (Q.Entry d) ℂ, ∀ z, eval z F = LinearMap.det (P ∘ₗ intertwining y z) := by
  classical
  let b := Module.finBasis ℂ (VertexMatrices Q d ℂ)
  let A : Matrix _ _ (MvPolynomial (Q.Entry d) ℂ) := Matrix.of fun i j =>
    ∑ e, C (b.repr (P (Pi.single e 1)) i) * (∑ k, C (b j (Q.doubledSource e.1) e.2.1 k) *
      X ⟨e.1, (k, e.2.2)⟩ - C ((arrowMatrix y e.1 * b j (Q.doubledTarget e.1)) e.2.1 e.2.2))
  refine ⟨A.det, fun z => ?_⟩
  rw [← LinearMap.det_toMatrix b, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  have h : intertwining y z (b j) =
      ∑ e, intertwining y z (b j) e • (Pi.single e 1 : Q.Entry d → ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single (intertwining y z (b j))]
    exact Finset.sum_congr rfl fun e _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, h]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, intertwining_apply, A, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    map_mul, map_sub, eval_C, eval_X]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

/-- **The orbit of a representation that is not destabilised is closed**: it contains each point of
its Zariski closure that is not destabilised. -/
theorem exists_changeBasis_eq [Fintype Q.I₁] {θ : Q.I₀ → ℤ} (hθ : ∑ v, θ v * (d v : ℤ) = 0)
    {y y' : Q.Entry d → ℂ} (hy : ¬ IsDestabilised θ y) (hy' : ¬ IsDestabilised θ y')
    (h : ∀ P : MvPolynomial (Q.Entry d) ℂ, (∀ g, eval (changeBasis g y) P = 0) → eval y' P = 0) :
    ∃ g, changeBasis g y = y' := by
  by_cases hd : ∀ v, d v = 0
  · exact ⟨fun _ => 1, funext fun e => (Fin.cast (hd _) e.2.1).elim0⟩
  push Not at hd
  obtain ⟨w, hw⟩ := hd
  have : NeZero (d w) := ⟨hw⟩
  obtain ⟨φ, hφ, h0⟩ : ∃ φ, intertwining y y' φ = 0 ∧ φ ≠ 0 := by
    by_contra! hinj
    obtain ⟨P, hP⟩ := (intertwining y y').exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 hinj)
    obtain ⟨F, hF⟩ := exists_polynomial_intertwining y P
    have h1 := h F fun g => by
      rw [hF]
      by_contra hdet
      let e := LinearMap.equivOfDetNeZero _ hdet
      have h2 : intertwining y (changeBasis g y) (fun v => (g v)⁻¹.val) = 0 := funext fun e => by
        change ((g (Q.doubledSource e.1))⁻¹.val * ((g (Q.doubledSource e.1)).val *
          arrowMatrix y e.1 * (g (Q.doubledTarget e.1))⁻¹.val) -
            arrowMatrix y e.1 * (g (Q.doubledTarget e.1))⁻¹.val) e.2.1 e.2.2 = 0
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, sub_self]
        rfl
      have h3 : (fun v => (g v)⁻¹.val : VertexMatrices Q d ℂ) = 0 :=
        e.map_eq_zero_iff.1 ((congrArg P h2).trans (map_zero P))
      exact (g w)⁻¹.ne_zero (congrFun h3 w)
    rw [hF, hP, LinearMap.det_id] at h1
    exact one_ne_zero h1
  have hφ' : ∀ a, φ (Q.doubledSource a) * arrowMatrix y' a =
      arrowMatrix y a * φ (Q.doubledTarget a) := fun a => Matrix.ext fun i j =>
    sub_eq_zero.1 (congrFun hφ ⟨a, (i, j)⟩)
  have hunit := isUnit_of_intertwines hθ hy hy' h0 hφ'
  refine ⟨fun v => (hunit v).unit⁻¹, funext fun e => ?_⟩
  change ((hunit (Q.doubledSource e.1)).unit⁻¹.val * arrowMatrix y e.1 *
    (hunit (Q.doubledTarget e.1)).unit.val) e.2.1 e.2.2 = arrowMatrix y' e.1 e.2.1 e.2.2
  rw [Matrix.mul_assoc, IsUnit.unit_spec, ← hφ', ← Matrix.mul_assoc, IsUnit.val_inv_mul,
    Matrix.one_mul]

end ShortProofs.QuiverStability

end
