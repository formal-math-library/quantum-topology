/-
Actions on tensor products of loop modules that are given by recurrences.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopUnique
import Canon.Lemmas.StatementNotions.MeromorphicTensor.CartanNumerator
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Residue

/-!
# Actions on tensor products of loop modules that are given by recurrences

Let `p` and `e` be coprime polynomials that are recurrences of the currents of the rotated module
`V(ζ)` and of `W`.  The contour integral in the formula for `x^+_i` on `V ⊗_ζ W` is a sequence with
the recurrence `e`, on which `p` gives the finite convolution of the polynomial `p(z) Ψ_i(z / ζ)`
with the current of `W`; for `x^-_i` the factors are exchanged.  These properties determine the
integrals, so an action on `V ⊗ W` that has them is a deformed Drinfeld tensor product.

## Main results

* `StatementNotions.MeromorphicTensor.isDrinfeldTensor_of_recurrences`
-/

noncomputable section

open Polynomial Finset Filter Topology LinearRecurrence TensorProduct
open QuantumGroup QuantumGroup.GTL QuantumGroup.QuantumAffine
open scoped ModuleCat Pointwise

namespace StatementNotions.MeromorphicTensor

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

section Hom

variable {R : Type*} [Ring R] [Algebra ℂ R] {ρ : QuantumAffine C q →ₐ[ℂ] R} {p : ℂ[X]} {i : I}

/-- A recurrence of `x^+_i` gives the same on the two series of the `φ^±_i`. -/
theorem aeval_phi_eq (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) (hρ : ρ (cHalf C q 1) = 1)
    (hp : aeval (seqShift R) p (fun k => ρ (x C q 1 i k)) = 0) :
    aeval (seqShift R) p (fun k => ρ (phi C q 1 i k)) =
      aeval (seqShift R) p fun k => ρ (phi C q (-1) i k) := by
  set d : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hd : d ≠ 0 := (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hq).2
  set Y := ρ (x C q (-1) i 0)
  set L : R →ₗ[ℂ] R := d • (LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y) with hL
  have h : ∀ k, L (ρ (x C q 1 i k)) = ρ (phi C q 1 i k) - ρ (phi C q (-1) i k) := fun k => by
    simp only [hL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Y]
    rw [map_x_commutator hρ, smul_smul, mul_inv_cancel₀ hd, one_smul, add_zero]
  rw [← sub_eq_zero, ← map_sub]
  funext k
  have := map_aeval_seqShift L p (fun k => ρ (x C q 1 i k)) k
  rw [hp, Pi.zero_apply, map_zero] at this
  simp only [h] at this
  exact this.symm

end Hom

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] {p : ℂ[X]} {i : I}

/-- **The function `Ψ_i(z / ζ)` as a fraction.** -/
theorem eval_smul_psiField_div (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) (hc : ∀ v : V, cHalf C q 1 • v = v)
    {ζ : ℂ} (hζ : ζ ≠ 0) (hp : aeval (seqShift (Module.End ℂ V)) p
      (fun k => ζ ^ k • Algebra.lsmul ℂ ℂ V (x C q 1 i k)) = 0) {z : ℂ} (hz : p.eval z ≠ 0) :
    p.eval z • psiField C q V i (z / ζ) = ∑ n ∈ range (p.natDegree + 1),
      z ^ n • aeval (seqShift (Module.End ℂ V)) p
        (fun k => ζ ^ k • Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) (-n) := by
  set g := p.comp (Polynomial.C ζ * X) with hg
  have hgz : g.eval (z / ζ) = p.eval z := by simp [hg, eval_comp, mul_div_cancel₀ z hζ]
  have hdeg : g.natDegree = p.natDegree := by
    rw [hg, natDegree_comp, natDegree_C_mul_X _ hζ, mul_one]
  have hgx : aeval (seqShift (Module.End ℂ V)) g
      (fun k => Algebra.lsmul ℂ ℂ V (x C q 1 i k)) = 0 := funext fun k => by
    rw [hg, aeval_seqShift_comp hζ, hp, Pi.zero_apply, smul_zero]
  have hgen : IsGeneratingPoly g fun n : ℕ => phiOp C q V 1 i (n + 1) := by
    have h : ∀ k : ℤ, 0 < k → aeval (seqShift (Module.End ℂ V)) g
        (fun k => Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) k = 0 := fun k hk => by
      rw [aeval_phi_eq hq (LinearMap.ext hc) hgx, aeval_seqShift_eq_sum]
      refine sum_eq_zero fun n _ => ?_
      rw [phi_eq_zero i (by simp; omega), map_zero, smul_zero]
    refine isGeneratingPoly_iff.2 fun f => ?_
    have h1 := aeval_seqShift_apply (f * g) (fun k => Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) 1
    rw [map_mul, Module.End.mul_apply, aeval_seqShift_eq_sum,
      sum_eq_zero fun n _ => by rw [h _ (by omega), smul_zero]] at h1
    refine Eq.trans (congrArg (fun c => evalSeq c (f * g)) (funext fun n => ?_)) h1.symm
    simp [phiOp, add_comm]
  have key := eval_smul_psiField i hgen (z := z / ζ) (by rwa [hgz])
  rw [hgz, hdeg] at key
  rw [key]
  refine sum_congr rfl fun n _ => ?_
  have h := aeval_seqShift_comp hζ p (fun k => Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) (-n)
  rw [← hg, aeval_seqShift_apply, neg_neg, zpow_natCast] at h
  rw [cartanNum, lsmul_evalSeq, div_pow, div_eq_mul_inv, mul_smul,
    inv_smul_eq_iff₀ (pow_ne_zero n hζ) |>.2]
  simpa only [neg_add_eq_sub] using h

/-- **Contour integrals around the poles of a current are determined by recurrences.** -/
theorem eventually_eq_finsum_circleIntegral {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℤˣ)
    (L : Module.End ℂ V →ₗ[ℂ] ℂ) {e N : ℂ[X]} (he : e.coeff 0 ≠ 0) (hpe : IsCoprime p e)
    (hex : aeval (seqShift (Module.End ℂ V)) e
      (fun k => ζ ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0) {F : ℂ → ℂ}
    (hF : ∀ z, p.eval z ≠ 0 → p.eval z * F z = N.eval z) {B : ℤ → ℂ}
    (hB : aeval (seqShift ℂ) e B = 0) (hB' : aeval (seqShift ℂ) p B =
      aeval (seqShift ℂ) N fun k => ζ ^ k * L (Algebra.lsmul ℂ ℂ V (x C q s i k))) (k : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), B k = ∑ᶠ z₀ ∈ RationalSeries.poles (xModeOp C q V s i),
      (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * z₀, ε),
        z ^ k * ζ⁻¹ * F z * L (RationalSeries.value (xModeOp C q V s i) (z / ζ)) := by
  set g := e.comp (Polynomial.C ζ * X) with hg
  have hg0 : g.coeff 0 ≠ 0 := by simpa [hg] using he
  have hgx : aeval (seqShift (Module.End ℂ V)) g
      (fun k => Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0 := funext fun k => by
    rw [hg, aeval_seqShift_comp hζ, hex, Pi.zero_apply, smul_zero]
  have hgen : IsGeneratingPoly g (xModeOp C q V s i) := by
    have := isGeneratingPoly_of_aeval_eq_zero hgx 0
    simp only [zero_add] at this
    exact this
  obtain ⟨Q, K, had, hQ⟩ := exists_isAdapted ⟨g, fun h => hg0 (by simp [h]), hgen⟩
  have hQp : ∀ z₀ ∈ Q, p.eval (ζ * z₀) ≠ 0 := fun z₀ hz₀ h => by
    have h0 : g.eval z₀ = 0 := (hQ ▸ mem_coe.2 hz₀ : z₀ ∈ RationalSeries.poles _) g hgen
    obtain ⟨a, b, hab⟩ := hpe
    have := congrArg (eval (ζ * z₀)) hab
    rw [hg, eval_comp, eval_mul, eval_C, eval_X] at h0
    simp [h, h0] at this
  have hpF : ∀ z₀ ∈ Q, ∀ᶠ z in 𝓝 (ζ * z₀), p.eval z ≠ 0 := fun z₀ hz₀ =>
    p.continuous.continuousAt.eventually_ne (hQp z₀ hz₀)
  have hQ0 : (0 : ℂ) ∉ Q := fun h => hg0 <| (coeff_zero_eq_eval_zero g).trans
    ((hQ ▸ mem_coe.2 h : (0 : ℂ) ∈ RationalSeries.poles _) g hgen)
  have hFa : ∀ z₀ ∈ Q, AnalyticAt ℂ F (ζ * z₀) := fun z₀ hz₀ => by
    have ha : ∀ (f : ℂ[X]), AnalyticAt ℂ (fun z => f.eval z) (ζ * z₀) := fun f =>
      AnalyticOnNhd.eval_polynomial f _ (Set.mem_univ _)
    refine ((ha N).fun_div (ha p) (hQp z₀ hz₀)).congr ?_
    filter_upwards [hpF z₀ hz₀] with z hz
    rw [← hF z hz, mul_div_cancel_left₀ _ hz]
  have key := eventually_eq_sum_circleIntegral
    (c := fun k => L (Algebra.lsmul ℂ ℂ V (x C q s i k))) (B := B) (F := F) (N := N) hζ hQ0
    (had.map L) (y := fun z => L (RationalSeries.value (xModeOp C q V s i) z))
    (fun z hz => by
      rw [had.value_eq hz, map_evalSeq]
      exact ((had.map L).value_eq hz).symm) he hpe ?_ hFa
    (fun z₀ hz₀ => (hpF z₀ hz₀).mono fun z hz => hF z hz) hB hB' k
  · simpa only [← hQ, finsum_mem_coe_finset] using key
  · funext k
    have := map_aeval_seqShift L e (fun k => ζ ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) k
    rw [hex, Pi.zero_apply, map_zero] at this
    simpa only [map_smul, smul_eq_mul, Pi.zero_apply] using this.symm

end Module

section Tensor

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

variable (C q V W) in
/-- The action on the first factor of a tensor product, rotated by `ζ`. -/
def leftAction (ζ : ℂˣ) : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  (Module.End.rTensorAlgHom ℂ V W).comp
    ((Algebra.lsmul ℂ ℂ V).comp (GarsideBaxter.Borel.scaleAffine C q ζ))

variable (C q V W) in
/-- The action on the second factor of a tensor product. -/
def rightAction : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  (Module.End.lTensorAlgHom ℂ W V).comp (Algebra.lsmul ℂ ℂ W)

omit [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The currents on the first factor. -/
theorem leftAction_x (ζ : ℂˣ) (s : ℤˣ) (i : I) (k : ℤ) : leftAction C q V W ζ (x C q s i k) =
    Module.End.rTensorAlgHom ℂ V W ((ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) := by
  rw [leftAction, AlgHom.comp_apply, AlgHom.comp_apply, GarsideBaxter.Borel.scaleAffine_x, map_smul,
    Units.val_zpow_eq_zpow_val]

omit [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The `φ^±_i` on the first factor. -/
theorem leftAction_phi (ζ : ℂˣ) (s : ℤˣ) (i : I) (k : ℤ) : leftAction C q V W ζ (phi C q s i k) =
    Module.End.rTensorAlgHom ℂ V W ((ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (phi C q s i k)) := by
  rw [leftAction, AlgHom.comp_apply, AlgHom.comp_apply, GarsideBaxter.Borel.scaleAffine_phi,
    map_smul, Units.val_zpow_eq_zpow_val]

/-- The two actions commute. -/
theorem commute_leftAction_rightAction (ζ : ℂˣ) (a b : QuantumAffine C q) :
    Commute (leftAction C q V W ζ a) (rightAction C q V W b) :=
  TensorProduct.ext' fun _ _ => rfl

/-- The matrix coefficient of an operator on a tensor product. -/
def pairCoeff (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    Module.End ℂ (V ⊗[ℂ] W) →ₗ[ℂ] ℂ :=
  dualDistrib ℂ V W (φ ⊗ₜ ψ) ∘ₗ LinearMap.applyₗ (v ⊗ₜ w)

variable {p e : ℂ[X]} {ζ : ℂˣ} {i : I} {X : ℤ → Module.End ℂ (V ⊗[ℂ] W)}

/-- **The raising operators.** -/
theorem xPlus_of_recurrences (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) (hcV : ∀ v : V, cHalf C q 1 • v = v)
    (hpe : IsCoprime p e) (he0 : e.coeff 0 ≠ 0)
    (hp : aeval (seqShift (Module.End ℂ V)) p
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q 1 i k)) = 0)
    (he : aeval (seqShift (Module.End ℂ W)) e (fun k => Algebra.lsmul ℂ ℂ W (x C q 1 i k)) = 0)
    (hXe : aeval (seqShift _) e X =
      aeval (seqShift _) e fun k => leftAction C q V W ζ (x C q 1 i k))
    (hXp : ∀ k, aeval (seqShift _) p X k = ∑ n ∈ range (p.natDegree + 1),
      aeval (seqShift _) p (fun k => leftAction C q V W ζ (phi C q 1 i k)) (-n) *
        rightAction C q V W (x C q 1 i (k + n)))
    (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ) (X k (v ⊗ₜ w)) =
      (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w +
        ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q W 1 i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            z ^ k * φ (psiField C q V i (z / ζ) v) *
              ψ (RationalSeries.value (xModeOp C q W 1 i) z w) := by
  set L := pairCoeff φ ψ v w with hL
  set a : ℕ → ℂ := fun n => φ (aeval (seqShift (Module.End ℂ V)) p
    (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) (-n) v) with ha
  have hleft : ∀ k, L (leftAction C q V W ζ (x C q 1 i k)) =
      (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w := fun k => by
    rw [leftAction_x, map_smul, map_smul, smul_eq_mul, mul_assoc]
    rfl
  have hpl : aeval (seqShift _) p (fun k => leftAction C q V W ζ (x C q 1 i k)) = 0 := by
    funext k
    simp only [leftAction_x]
    exact (map_aeval_seqShift (Module.End.rTensorAlgHom ℂ V W).toLinearMap p _ k).symm.trans
      (by rw [hp, Pi.zero_apply, map_zero, Pi.zero_apply])
  have key := eventually_eq_finsum_circleIntegral (V := W) (i := i) (p := p) (e := e)
    (N := ∑ n ∈ range (p.natDegree + 1), Polynomial.C (a n) * Polynomial.X ^ n) one_ne_zero 1
    (ψ ∘ₗ LinearMap.applyₗ w) he0 hpe (by simpa using he)
    (F := fun z => φ (psiField C q V i (z / ζ) v)) (fun z hz => ?_)
    (B := fun k => L (X k - leftAction C q V W ζ (x C q 1 i k))) ?_ ?_ k
  · filter_upwards [key] with ε hε
    rw [map_sub, hleft, sub_eq_iff_eq_add'] at hε
    simp only [one_mul, inv_one, mul_one, div_one] at hε
    exact hε
  · have := congrArg (fun A : Module.End ℂ V => φ (A v))
      (eval_smul_psiField_div hq hcV ζ.ne_zero hp hz)
    simp only [LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum, smul_eq_mul] at this
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, this, ha, mul_comm]
  · funext k
    rw [← map_aeval_seqShift]
    have := map_sub (aeval (seqShift _) e) X fun k => leftAction C q V W ζ (x C q 1 i k)
    rw [hXe, sub_self] at this
    exact (congrArg L (congrFun this k)).trans (map_zero L)
  · funext k
    rw [← map_aeval_seqShift, aeval_seqShift_sum]
    have := map_sub (aeval (seqShift _) p) X fun k => leftAction C q V W ζ (x C q 1 i k)
    rw [hpl, sub_zero] at this
    refine (congrArg L ((congrFun this k).trans (hXp k))).trans ?_
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [leftAction_phi]
    have h := map_aeval_seqShift (Module.End.rTensorAlgHom ℂ V W).toLinearMap p
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (phi C q 1 i k)) (-n)
    simp only [AlgHom.toLinearMap_apply] at h
    rw [← h, one_zpow, one_mul]
    rfl

/-- **The lowering operators.** -/
theorem xMinus_of_recurrences (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) (hcW : ∀ w : W, cHalf C q 1 • w = w)
    (hpe : IsCoprime p e) (hp0 : p.coeff 0 ≠ 0)
    (hp : aeval (seqShift (Module.End ℂ V)) p
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q (-1) i k)) = 0)
    (he : ∀ s, aeval (seqShift (Module.End ℂ W)) e
      (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) = 0)
    (hXp : aeval (seqShift _) p X =
      aeval (seqShift _) p fun k => rightAction C q V W (x C q (-1) i k))
    (hXe : ∀ k, aeval (seqShift _) e X k = ∑ n ∈ range (e.natDegree + 1),
      leftAction C q V W ζ (x C q (-1) i (k + n)) *
        aeval (seqShift _) e (fun k => rightAction C q V W (phi C q 1 i k)) (-n))
    (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ) (X k (v ⊗ₜ w)) =
      φ v * ψ (x C q (-1) i k • w) +
        ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q V (-1) i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * p, ε),
            z ^ k * (ζ : ℂ)⁻¹ * φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) *
              ψ (psiField C q W i z w) := by
  set L := pairCoeff φ ψ v w with hL
  set a : ℕ → ℂ := fun n => ψ (aeval (seqShift (Module.End ℂ W)) e
    (fun k => Algebra.lsmul ℂ ℂ W (phi C q 1 i k)) (-n) w) with ha
  have hel : aeval (seqShift _) e (fun k => rightAction C q V W (x C q (-1) i k)) = 0 := by
    funext k
    exact (map_aeval_seqShift (Module.End.lTensorAlgHom ℂ W V).toLinearMap e
      (fun k => Algebra.lsmul ℂ ℂ W (x C q (-1) i k)) k).symm.trans
        (by rw [he, Pi.zero_apply, map_zero, Pi.zero_apply])
  have key := eventually_eq_finsum_circleIntegral (V := V) (i := i) (p := e) (e := p)
    (N := ∑ n ∈ range (e.natDegree + 1), Polynomial.C (a n) * Polynomial.X ^ n) ζ.ne_zero (-1)
    (φ ∘ₗ LinearMap.applyₗ v) hp0 hpe.symm hp
    (F := fun z => ψ (psiField C q W i z w)) (fun z hz => ?_)
    (B := fun k => L (X k - rightAction C q V W (x C q (-1) i k))) ?_ ?_ k
  · filter_upwards [key] with ε hε
    rw [map_sub, sub_eq_iff_eq_add'] at hε
    refine hε.trans (congrArg (_ + ·) (finsum_mem_congr rfl fun z₀ _ => ?_))
    exact congrArg _ (congrArg (fun f : ℂ → ℂ => ∮ z in C(ζ * z₀, ε), f z)
      (_root_.funext fun z => mul_right_comm _ _ _))
  · have := congrArg (fun A : Module.End ℂ W => ψ (A w)) (eval_smul_psiField_div hq hcW one_ne_zero
      (by simpa only [one_zpow, one_smul] using he 1) hz)
    simp only [LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum, smul_eq_mul, div_one,
      one_zpow, one_smul] at this
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, this, ha, mul_comm]
  · funext k
    rw [← map_aeval_seqShift]
    have := map_sub (aeval (seqShift _) p) X fun k => rightAction C q V W (x C q (-1) i k)
    rw [hXp, sub_self] at this
    exact (congrArg L (congrFun this k)).trans (map_zero L)
  · funext k
    rw [← map_aeval_seqShift, aeval_seqShift_sum]
    have := map_sub (aeval (seqShift _) e) X fun k => rightAction C q V W (x C q (-1) i k)
    rw [hel, sub_zero] at this
    refine (congrArg L ((congrFun this k).trans (hXe k))).trans ?_
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    have h := map_aeval_seqShift (Module.End.lTensorAlgHom ℂ W V).toLinearMap e
      (fun k => Algebra.lsmul ℂ ℂ W (phi C q 1 i k)) (-n)
    simp only [AlgHom.toLinearMap_apply] at h
    rw [leftAction_x, map_smul, smul_mul_assoc, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
    refine congrArg _ ?_
    rw [mul_comm]
    exact congrArg L (congrArg (_ * ·) h.symm)

/-- **An action with the recurrences of the contour integrals is a deformed Drinfeld tensor
product.** -/
theorem isDrinfeldTensor_of_recurrences [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hq : ∀ i, (qPow C q i : ℂ) ^ 4 ≠ 1) (hcV : ∀ v : V, cHalf C q 1 • v = v)
    (hcW : ∀ w : W, cHalf C q 1 • w = w)
    (hd : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W))
    (hpe : IsCoprime p e) (hp0 : p.coeff 0 ≠ 0) (he0 : e.coeff 0 ≠ 0)
    (hp : ∀ s i, aeval (seqShift (Module.End ℂ V)) p
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0)
    (he : ∀ s i, aeval (seqShift (Module.End ℂ W)) e
      (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) = 0)
    (D : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W)) (hD : D (cHalf C q 1) = 1)
    (hphi : ∀ (s : ℤˣ) (i : I) (m : ℕ), D (phi C q s i ((s : ℤ) * m)) = ∑ n ∈ range (m + 1),
      leftAction C q V W ζ (phi C q s i ((s : ℤ) * n)) *
        rightAction C q V W (phi C q s i ((s : ℤ) * (m - n : ℕ))))
    (hplus : ∀ i, aeval (seqShift _) e (fun k => D (x C q 1 i k)) =
      aeval (seqShift _) e fun k => leftAction C q V W ζ (x C q 1 i k))
    (hplus' : ∀ i k, aeval (seqShift _) p (fun k => D (x C q 1 i k)) k =
      ∑ n ∈ range (p.natDegree + 1), aeval (seqShift _) p
        (fun k => leftAction C q V W ζ (phi C q 1 i k)) (-n) *
          rightAction C q V W (x C q 1 i (k + n)))
    (hminus : ∀ i, aeval (seqShift _) p (fun k => D (x C q (-1) i k)) =
      aeval (seqShift _) p fun k => rightAction C q V W (x C q (-1) i k))
    (hminus' : ∀ i k, aeval (seqShift _) e (fun k => D (x C q (-1) i k)) k =
      ∑ n ∈ range (e.natDegree + 1), leftAction C q V W ζ (x C q (-1) i (k + n)) *
        aeval (seqShift _) e (fun k => rightAction C q V W (phi C q 1 i k)) (-n)) :
    QuantumAffine.IsDrinfeldTensor C q ζ (twistEquiv D) := by
  refine isDrinfeldTensor_twist hcV hcW hd D hD (fun s i m v w => ?_)
    (fun i => xPlus_of_recurrences (hq i) hcV hpe he0 (hp 1 i) (he 1 i) (hplus i) (hplus' i))
    fun i => xMinus_of_recurrences (hq i) hcW hpe hp0 (hp (-1) i) (fun s => he s i) (hminus i)
      (hminus' i)
  rw [hphi, LinearMap.sum_apply]
  refine sum_congr rfl fun n _ => ?_
  rw [leftAction_phi, map_smul, smul_mul_assoc]
  rfl

end Tensor

end StatementNotions.MeromorphicTensor

end
