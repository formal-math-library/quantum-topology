/-
Changes of complex charts over the real numbers.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Changes of complex charts over the real numbers

The real change of coordinates is the complex one.
-/

open scoped ContDiff
open Complex (I)

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The real derivative of a change of coordinates is the complex one. -/
theorem tangentCoordChange_real {x y z : X} (hx : z ∈ (extChartAt 𝓘(ℂ, E) x).source)
    (hy : z ∈ (extChartAt 𝓘(ℂ, E) y).source) :
    tangentCoordChange 𝓘(ℝ, E) x y z =
      (tangentCoordChange 𝓘(ℂ, E) x y z).restrictScalars ℝ := by
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E)) ⟨hx, hy⟩
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  have h' := (h.restrictScalars ℝ).fderiv
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact h'

end Manifold

end
