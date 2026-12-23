/-
Contact forms are positive for one orientation alone.
-/
import Canon.Manifold3.Contact

/-!
# The orientation of a contact form

## Main result

* `Manifold3.IsContactForm.not_neg`: a form is not a contact form for both orientations.
-/

open Module

open scoped Manifold ContDiff

namespace Manifold3

/-- **A form is not a contact form for both orientations.** -/
theorem IsContactForm.not_neg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactForm o α) (x : M) : ¬ IsContactForm (-o) α := fun h' => by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨e 0⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    finBasis ℝ (EuclideanSpace ℝ (Fin 3))
  let Ω := (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
    (Manifold.extDeriv (𝓡 3) α) x).toAlternatingMap.domDomCongr e
  have h1 : 0 < Ω (b.adjustToOrientation (o.toFun x)) :=
    h.2 x _ (b.orientation_adjustToOrientation _)
  have h2 : 0 < Ω (b.adjustToOrientation ((-o).toFun x)) :=
    h'.2 x _ (b.orientation_adjustToOrientation _)
  rw [AlternatingMap.eq_smul_basis_det (b.adjustToOrientation (o.toFun x)) Ω] at h2
  have h3 := (Basis.orientation_eq_iff_det_pos _ _).2 (pos_of_mul_pos_right h2 h1.le)
  rw [Basis.orientation_adjustToOrientation, Basis.orientation_adjustToOrientation] at h3
  exact Module.Ray.ne_neg_self _ h3

end Manifold3
