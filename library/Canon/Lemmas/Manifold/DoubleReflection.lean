import Canon.Lemmas.Manifold.DoubleModels
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The mirror image of the half-space is an orthogonal reflection

The map `DoubleModels.reflect n`, which embeds the second copy of the closed half-space in
Euclidean space, is the orthogonal reflection in the hyperplane `x₀ = 0`; its determinant is
`-1`.  This is what makes the second copy of the half-space carry the reversed orientation.
-/

open Module

namespace DoubleModels

variable (n : ℕ) [NeZero n]

/-- The reflection `reflect n` is the orthogonal reflection in the hyperplane orthogonal to the
first basis vector. -/
theorem reflection_single_eq_reflect (x : EuclideanSpace ℝ (Fin n)) :
    (Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection x =
      reflect n x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  by_cases hi : i = 0
  · subst hi
    rw [reflect_apply_zero]
    simp [EuclideanSpace.inner_single_left]
    ring
  · rw [reflect_apply_of_ne n _ hi]
    simp [hi, EuclideanSpace.inner_single_left]

/-- The orthogonal reflection in the hyperplane orthogonal to the first basis vector has negative
determinant. -/
theorem det_reflection_single_neg :
    LinearMap.det
      ((Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection.toLinearEquiv :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) < 0 := by
  have hv : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y 0) h
    simp at this
  have h1 := (Submodule.span ℝ {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  rw [show ((Submodule.span ℝ
      {EuclideanSpace.single (0 : Fin n) (1 : ℝ)})ᗮ.reflection.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = _ from rfl, h1]
  norm_num

end DoubleModels
