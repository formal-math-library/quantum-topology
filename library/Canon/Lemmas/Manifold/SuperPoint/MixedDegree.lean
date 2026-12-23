import Canon.Lemmas.Manifold.SuperPoint.Universal
import Canon.Lemmas.Manifold.SuperPoint.Pullback
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Sums of monomials of mixed degree

A sum of monomials of several degrees which has value zero at the universal points near `x₀` has
value zero at every point over `x₀`, and the product of the values of two monomials is the value
of the monomial of their product.  So the values at a point over `x₀` make a homomorphism on the
germs at `x₀` of functions on the odd tangent bundle.

## Main results

* `Manifold.SuperPoint.sum_evalMonomial_eq_zero_of_universal`: the well-definedness.
* `Manifold.SuperPoint.evalMonomial_mul_evalMonomial`: the multiplicativity.
-/

open Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Type*} [Ring A] [Algebra ℝ A]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The product of the values of two monomials is the value of their product monomial. -/
theorem evalMonomial_mul_evalMonomial {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A}
    {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A} (hc : ∀ f g, Commute (φ f) (D g)) {k l : ℕ}
    (f f' : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) (g' : Fin l → C^∞⟮I, M; ℝ⟯) :
    evalMonomial φ D f g * evalMonomial φ D f' g' =
      evalMonomial φ D (f * f') (Fin.append g g') := by
  have h : (List.ofFn fun a => D (Fin.append g g' a)) =
      (List.ofFn fun a => D (g a)) ++ List.ofFn fun a => D (g' a) := by
    rw [List.ofFn_add]
    simp
  rw [evalMonomial, evalMonomial, evalMonomial, h, List.prod_append, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (List.ofFn _).prod (φ f'), ← (List.commute_prod_ofFn fun a => hc f' (g a)).eq,
    mul_assoc]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The value of a monomial does not see a renumbering of its degree. -/
theorem evalMonomial_cast (φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A) (D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A) {k l : ℕ}
    (h : k = l) (f : C^∞⟮I, M; ℝ⟯) (g : Fin k → C^∞⟮I, M; ℝ⟯) :
    evalMonomial φ D f (fun a => g (Fin.cast h.symm a)) = evalMonomial φ D f g := by
  subst h
  rfl

/-- At the universal point over `y` the monomial `f dg₁ ∧ ⋯ ∧ dgₖ` has its value at `y` as
component of degree `k` and no other. -/
theorem toForms_evalMonomial_universal (y : M) {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (g : Fin k → C^∞⟮I, M; ℝ⟯) (q : ℕ) (v : Fin q → E) :
    ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))
        (evalMonomial (universalHom I y) (universalDer I y) f g) q v =
      if h : k = q then f y * diffWedge I g y (fun a => v (Fin.cast h a)) else 0 := by
  let w : Fin k → Module.Dual ℝ E := fun a => (mvfderiv I (g a) y).toLinearMap
  have hterm : evalMonomial (universalHom I y) (universalDer I y) f g =
      f y • ExteriorAlgebra.ιMulti ℝ k w := by
    rw [evalMonomial, universalHom_apply, ← Algebra.smul_def, ExteriorAlgebra.ιMulti_apply]
    rfl
  rw [hterm, ExteriorAlgebra.toForms_apply, map_smul, smul_eq_mul]
  split_ifs with h
  · subst h
    refine congrArg (f y * ·) ?_
    refine (ExteriorAlgebra.formCoeff_ιMulti _ _ _).trans ?_
    refine Eq.trans ?_ (diffWedge_apply g y _).symm
    rw [← Matrix.det_transpose]
    rfl
  · rw [ExteriorAlgebra.formCoeff_ιMulti_of_ne _ h, mul_zero]

variable [I.Boundaryless] [T2Space M] {ε : A →ₐ[ℝ] ℝ} {N : ℕ} {x₀ : M}
  {φ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] A} {D : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] A}

/-- **Values are determined by the values at the universal points.** -/
theorem sum_evalMonomial_eq_zero_of_universal (hN : LinearMap.ker ε.toLinearMap ^ N = ⊥)
    (hx : ∀ f, ε (φ f) = f x₀) (hD : ∀ f g, D (f * g) = D f * φ g + φ f * D g)
    (hc : ∀ f g, Commute (φ f) (D g)) (ha : ∀ f g, D f * D g = -(D g * D f))
    {S : Type*} [Fintype S] (deg : S → ℕ) (f : S → C^∞⟮I, M; ℝ⟯)
    (g : (s : S) → Fin (deg s) → C^∞⟮I, M; ℝ⟯)
    (h : ∀ᶠ y in 𝓝 x₀,
      ∑ s, evalMonomial (universalHom I y) (universalDer I y) (f s) (g s) = 0) :
    ∑ s, evalMonomial φ D (f s) (g s) = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image deg)
    (fun s _ => Finset.mem_image_of_mem deg (Finset.mem_univ s))]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [Finset.sum_congr rfl fun s _ => (evalMonomial_cast φ D s.2 (f s.1) (g s.1)).symm]
  refine sum_evalMonomial_eq_zero hN hx hD hc ha (S := {s : S // deg s = k}) (fun s => f s.1)
    (fun s a => g s.1 (Fin.cast s.2.symm a)) ?_
  filter_upwards [h] with y hy v
  have h1 := congrArg (fun c => ExteriorAlgebra.toForms
    (LinearEquiv.refl ℝ (Module.Dual ℝ E)) c k v) hy
  let ev : ((q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ) →+ ℝ :=
    { toFun := fun ζ => ζ k v, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h2 : ∑ s, ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))
      (evalMonomial (universalHom I y) (universalDer I y) (f s) (g s)) k v = 0 := by
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [map_sum]
      exact (map_sum ev (fun s => ExteriorAlgebra.toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E))
        (evalMonomial (universalHom I y) (universalDer I y) (f s) (g s))) Finset.univ).symm
    · rw [map_zero]
      rfl
  rw [Finset.sum_congr rfl fun s _ => toForms_evalMonomial_universal y (f s) (g s) k v] at h2
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => deg s = k)] at h2
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s => ¬ deg s = k)
      (fun s hs => dif_neg (Finset.mem_filter.1 hs).2), add_zero,
    ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ] at h2
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h2
  obtain ⟨s, hs⟩ := s
  subst hs
  rw [dif_pos rfl]
  rfl

end Manifold.SuperPoint

end
