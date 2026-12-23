/-
Tangent coordinate changes on a model space.
-/
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The model space as a manifold over itself

On the model space `H` of a model with corners `I`, every preferred chart is the identity, so the
derivative of the change of coordinates between any two preferred charts is the identity.
-/

open scoped Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- On the model space `H`, viewed as a manifold over itself, the derivative of the change of
coordinates between the preferred charts at `x` and at `x₀` is the identity of `E`. -/
theorem tangentCoordChange_modelSpace (x x₀ : H) (v : E) :
    tangentCoordChange I x x₀ x v = v := by
  rw [tangentCoordChange_def]
  have h : fderivWithin ℝ (extChartAt I x₀ ∘ (extChartAt I x).symm) (Set.range I)
      (extChartAt I x x) = fderivWithin ℝ id (Set.range I) (extChartAt I x x) := by
    apply fderivWithin_congr
    · intro y hy
      obtain ⟨z, rfl⟩ := hy
      simp [chartAt_self_eq]
    · simp [chartAt_self_eq]
  rw [h, fderivWithin_id]
  · rfl
  · exact I.uniqueDiffOn _ (by simp)

end Manifold
