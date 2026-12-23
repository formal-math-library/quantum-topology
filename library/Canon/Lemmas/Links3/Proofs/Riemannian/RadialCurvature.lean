import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Radial
import Canon.Published3.Riemannian.JacobiOperator

/-!
# The radial curvature is a Jacobi operator

In the equations for a metric in normal coordinates the curvature enters by a linear operator that
is computed from the inverse metric and the components of the curvature tensor.  It is the official
Jacobi operator of the radial vector.

## Main result

* `Published3.Links.RadialCurvature.coe_radialCurvature`: the operators agree.
-/

namespace Published3.Links.RadialCurvature

open _root_.Riemannian _root_.Riemannian.Coord

/-- **The radial curvature** at a point `y` is the Jacobi operator of the vector `y`. -/
theorem coe_radialCurvature {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} {y : Space n} (hg : IsMetricOn g U) (hy : y ∈ U) :
    ⇑(radialCurvature g y) = Published3.Riemannian.jacobiOperator g y y :=
  funext (radialCurvature_apply hg hy)

end Published3.Links.RadialCurvature
