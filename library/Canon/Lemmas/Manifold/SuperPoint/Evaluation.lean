import Canon.Lemmas.Manifold.SuperPoint.Evaluation.Basic
import Canon.Lemmas.Manifold.SuperPoint.Coordinates
import Canon.Lemmas.Manifold.SuperPoint.Monomial
import Canon.Lemmas.Manifold.SuperPoint.OddProduct
import Canon.Lemmas.Manifold.SuperPoint.Localize

/-!
# The value of differential forms at a point of the odd tangent bundle

A point with odd parameters of the odd tangent bundle of a manifold is a homomorphism `φ` over a
point `x₀` and a derivation `D` along it with pairwise anticommuting values.  The monomial
`f dg₁ ∧ ⋯ ∧ dgₖ` takes the value `φ f * D g₁ * ⋯ * D gₖ` there.  A sum of monomials which
vanishes near `x₀` as a form takes the value zero, and every smooth form is such a sum near
`x₀` (`exists_eventually_eq_sum_monomial`), so smooth forms have values at these points; the
exterior derivative gives the change of the value under the odd translation `φ ↦ φ + c D`.

## Main results

* `Manifold.SuperPoint.sum_evalMonomial_eq_zero`: the value depends on the form alone.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [Ring A] [Algebra ℝ A]

/-- The value `φ f * D g₁ * ⋯ * D gₖ` of the monomial `f dg₁ ∧ ⋯ ∧ dgₖ` at `(φ, D)`. -/
def evalMonomial (φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A) {k : ℕ}
    (f : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) : A :=
  φ f * (List.ofFn fun a => D (g a)).prod

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The value of a monomial after the odd translation `φ' = φ + c D`. -/
theorem evalMonomial_translate (φ φ' : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A) (c : A)
    {k : ℕ} {f : C^∞⟮I, M; ℝ⟯} (h : φ' f = φ f + c * D f) (g : Fin k → C^∞⟮I, M; ℝ⟯) :
    evalMonomial φ' D f g = evalMonomial φ D f g + c * evalMonomial φ D 1 (Fin.cons f g) := by
  simp only [evalMonomial, h, add_mul, map_one, one_mul, List.ofFn_succ, List.prod_cons,
    Fin.cons_zero, Fin.cons_succ, mul_assoc]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- The value of a monomial is natural in the algebra. -/
theorem map_evalMonomial {B : Type*} [Ring B] [Algebra ℝ B] (Ψ : A →ₐ[ℝ] B)
    (φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A) {k : ℕ}
    (f : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) :
    Ψ (evalMonomial φ D f g) = evalMonomial (Ψ.comp φ) (Ψ.toLinearMap.comp D) f g := by
  simp [evalMonomial, map_list_prod, Function.comp_def]

variable {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M} {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A}
  {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}

/-- **The value depends on the form alone**: a sum of monomials which vanishes near `x₀` as a
form has value zero at a point over `x₀`. -/
theorem sum_evalMonomial_eq_zero (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
    (hx : ∀ f, ε (φ f) = f x₀) (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g)
    (hc : ∀ f g, Commute (φ f) (D g)) (ha : ∀ f g, D f * D g = -(D g * D f)) {k : ℕ}
    {S : Type*} [Fintype S] (f : S → C^∞⟮I, M; ℝ⟯) (g : S → Fin k → C^∞⟮I, M; ℝ⟯)
    (h : ∀ᶠ y in 𝓝 x₀, ∀ v : Fin k → TangentSpace I y,
      ∑ s, f s y * diffWedge I (g s) y v = 0) :
    ∑ s, evalMonomial φ D (f s) (g s) = 0 := by
  obtain ⟨Y, P, hY, hP, hPY, hPd⟩ := exists_coords I x₀ (Module.finBasis ℝ E)
  have hexp : ∀ s, evalMonomial φ D (f s) (g s) = ∑ J : Fin k → Fin (Module.finrank ℝ E),
      (List.ofFn fun a => D (Y (J a))).prod * φ (f s * ∏ a, P (J a) (g s a)) := by
    intro s
    have h1 : (List.ofFn fun a => D (g s a)).prod =
        (List.ofFn fun a => ∑ i, D (Y i) * φ (P i (g s a))).prod := by
      refine congrArg (fun d => (List.ofFn d).prod) (funext fun a => ?_)
      exact derivation_chain_rule hN hx hY hD hc P hP hPY (g s a)
    have h2 := List.prod_ofFn_sum_mul φ.toRingHom (fun i => D (Y i)) (fun r i => hc r (Y i))
      (fun a i => P i (g s a))
    rw [evalMonomial, h1]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul φ (f s), ← mul_assoc, ← mul_assoc,
      (List.commute_prod_ofFn fun a => hc (f s) (Y (J a))).eq]
  simp only [hexp]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← map_sum]
  refine List.sum_prod_ofFn_mul_eq_zero _ (fun i j => ha _ _) _ fun J => ?_
  have h0 : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
      φ (∑ s, f s * ∏ a, P ((J ∘ σ) a) (g s a)) =
        φ (∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) •
          ∑ s, f s * ∏ a, P ((J ∘ σ) a) (g s a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, Units.smul_def, Int.cast_smul_eq_zsmul]
  refine h0.trans (map_eq_zero_of_eventuallyEq_zero hN hx ?_)
  filter_upwards [h, eventually_all.2 fun s => eventually_all.2 fun a => hPd (g s a)] with y hy hPy
  let evy : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : M => ℝ) y).comp ContMDiffMap.coeFnAlgHom
  have hevy : ∀ G : C^∞⟮I, M; ℝ⟯, evy G = G y := fun _ => rfl
  rw [← hevy]
  simp only [map_sum, map_smul, map_mul, map_prod]
  simp only [hevy, smul_eq_mul, Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_comm]
  set w : Fin k → TangentSpace I y :=
    fun c => tangentCoordChange I x₀ y y (Module.finBasis ℝ E (J c)) with hw
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (hy w)
  rw [diffWedge_apply (g s) y w, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have e : ∀ a, mvfderiv I (g s a) y (w (σ a)) = P (J (σ a)) (g s a) y := fun a => hPy s a _
  simp only [Matrix.transpose_apply, Matrix.of_apply, e, Function.comp_apply]
  ring

end Manifold.SuperPoint

end
