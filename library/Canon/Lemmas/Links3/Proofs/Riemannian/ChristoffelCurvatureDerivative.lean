import Canon.Lemmas.Riemannian.Coordinate.SecondBianchi
import Canon.Published3.Riemannian.ConnectionCurvature

/-!
# The covariant derivative of the curvature tensor of a metric

## Main results

* `covCurvature_agreement`: the covariant derivative of the curvature tensor of a metric is the
  official one of the connection with its Christoffel symbols.
-/

open Riemannian

namespace Published3.Links.CurvatureDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The curvature tensor of a metric is that of the connection with its Christoffel symbols. -/
theorem curvature_eq (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature g y u v w = Published3.Riemannian.connectionCurvature (christoffel g) y u v w :=
  rfl

/-- **The covariant derivative of the curvature tensor.** For every metric in coordinates it is the
official one of the connection whose symbols are the Christoffel symbols of the metric. -/
theorem covCurvature_agreement (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y a u v w : E) :
    covCurvature g y a u v w =
      Published3.Riemannian.connectionCurvatureDeriv (christoffel g) y a u v w := by
  simp only [covCurvature, curvature_eq, Published3.Riemannian.connectionCurvatureDeriv]

end Published3.Links.CurvatureDerivative
