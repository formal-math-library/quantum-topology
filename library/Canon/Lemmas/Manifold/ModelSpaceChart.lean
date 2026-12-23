/-
The preferred charts of a model space and their tangent coordinate changes; the coordinate of the
closed half line.
-/
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Charts of a model space

On the model space `H` of a model with corners `I`, viewed as a manifold over itself, every
preferred chart is the identity.  The extended chart at any point is therefore `I` itself, and the
derivative of the change of coordinates between any two preferred charts, at any point, is the
identity.

For the closed half line, the model with corners sends a vector `z` of the line to the point of
coordinate `max (z 0) 0`; within the half line the derivative of `z ↦ max (z 0) 0` at the origin
is the coordinate.
-/

open Set
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- On the model space, the extended chart at any point is the model with corners. -/
theorem extChartAt_modelSpace_apply (x₀ x : H) : extChartAt I x₀ x = I x := by
  simp [chartAt_self_eq]

/-- On the model space, the inverse of the extended chart at any point is the inverse of the
model with corners. -/
theorem extChartAt_modelSpace_symm_apply (x₀ : H) (z : E) :
    (extChartAt I x₀).symm z = I.symm z := by
  simp [chartAt_self_eq]

/-- On the model space `H`, viewed as a manifold over itself, the derivative of the change of
coordinates between any two preferred charts, at any point, is the identity of `E`. -/
theorem tangentCoordChange_modelSpace_eq_id (x y z : H) :
    tangentCoordChange I x y z = ContinuousLinearMap.id ℝ E := by
  rw [tangentCoordChange_def]
  have h : fderivWithin ℝ (extChartAt I y ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x z) = fderivWithin ℝ id (range I) (extChartAt I x z) := by
    apply fderivWithin_congr
    · intro w hw
      obtain ⟨u, rfl⟩ := hw
      simp [chartAt_self_eq]
    · simp [chartAt_self_eq]
  rw [h, fderivWithin_id]
  exact I.uniqueDiffOn _ (by simp)

end Manifold

namespace EuclideanHalfSpace

/-- The coordinate of the point of the half line with coordinates `z`, where `z` is any vector of
the line: it is `max (z 0) 0`. -/
theorem modelWithCorners_symm_apply_zero (z : EuclideanSpace ℝ (Fin 1)) :
    ((𝓡∂ 1).symm z).1 0 = max (z 0) 0 := by
  simp [modelWithCornersEuclideanHalfSpace_symm_apply]

/-- Within the closed half line, the derivative at the origin of `z ↦ max (z 0) 0` is the
coordinate. -/
theorem fderivWithin_max_coord (e : EuclideanSpace ℝ (Fin 1)) :
    fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 1) => max (z 0) 0) (range (𝓡∂ 1)) 0 e =
      e 0 := by
  have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 1)) (0 : EuclideanSpace ℝ (Fin 1)) :=
    (𝓡∂ 1).uniqueDiffOn _ ⟨0, rfl⟩
  have hcongr : fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 1) => max (z 0) 0)
      (range (𝓡∂ 1)) 0 = fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 1) =>
        EuclideanSpace.proj (0 : Fin 1) z) (range (𝓡∂ 1)) 0 := by
    apply fderivWithin_congr
    · intro z hz
      rw [range_modelWithCornersEuclideanHalfSpace] at hz
      simp [max_eq_left (show (0 : ℝ) ≤ z 0 from hz)]
    · simp
  rw [hcongr, (EuclideanSpace.proj (0 : Fin 1)).fderivWithin hu]
  simp

end EuclideanHalfSpace
