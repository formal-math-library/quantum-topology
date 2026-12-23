/-
Vector fields with the same direction give the same monopole equations.
-/
import Canon.MonopoleFloer.Configuration

/-!
# Vector fields with the same direction

A vector field on a three-manifold chooses the spin-c structure of the monopole equations. The
equations depend only on its direction.

## Main results

* `MonopoleFloer.starCurvature_eq_of_direction_eq`: the curvature.
* `MonopoleFloer.gradient_eq_of_direction_eq`: the equations.
* `MonopoleFloer.gaugeField_eq_of_direction_eq`: gauge transformations.
-/

open Manifold SeibergWitten Set
open scoped ContDiff Manifold

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y}

/-- The curvature depends on the vector field only through its direction. -/
theorem starCurvature_eq_of_direction_eq (h : direction he u = direction he u') :
    starCurvature he u = starCurvature he u' := by
  funext a y k
  simp only [starCurvature, curvature, h]

/-- The equations depend on the vector field only through its direction. -/
theorem gradient_eq_of_direction_eq (h : direction he u = direction he u') :
    gradient he u = gradient he u' := by
  funext q x
  simp only [gradient, starCurvature_eq_of_direction_eq h, diracOperator, dirac, spinorDeriv, h]

/-- Gauge transformations depend on the vector field only through its direction. -/
theorem gaugeField_eq_of_direction_eq (h : direction he u = direction he u') :
    gaugeField he u = gaugeField he u' := by
  funext g x
  simp only [gaugeField, h]

end MonopoleFloer
