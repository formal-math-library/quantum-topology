import Canon.Lemmas.Riemannian.Surgery.Metric.ConformalChange
import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability
import Canon.Published3.Riemannian.ChristoffelFirstKind
import Canon.Published3.Riemannian.Hessian
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# Gradient, Hessian and Christoffel symbols of metrics in coordinates

The conformal change of a metric is computed with a gradient and a Hessian, and the stability of
positive curvature with Christoffel symbols that are read from the derivatives of the metric. They
are the official ones.

## Main results

* `Published3.Links.ConformalChange.grad_eq_gradient`, `hessian_eq`: gradient and Hessian.
* `Published3.Links.ConformalChange.jetChristoffelLower_metricJet2`: the Christoffel symbols.
-/

namespace Published3.Links.ConformalChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u v : E)

/-- **The gradient** for a metric in coordinates is the official one. -/
theorem grad_eq_gradient :
    Riemannian.ConformalChange.grad g f = Published3.Riemannian.gradient g f :=
  funext fun y => (Published3.Riemannian.gradient_eq_inverse g f y).symm

/-- **The Hessian** for a metric in coordinates is the official one. -/
theorem hessian_eq :
    Riemannian.ConformalChange.hessian g f y u v = Published3.Riemannian.hessian g f y u v :=
  rfl

/-- **The Christoffel symbols of the first kind** read from the derivatives of a metric at a point
are the official ones. -/
theorem jetChristoffelLower_metricJet2 (w : E) :
    Riemannian.jetChristoffelLower (Riemannian.metricJet2 g y) u v w =
      Published3.Riemannian.christoffelFirstKind g y u v w :=
  rfl

end Published3.Links.ConformalChange
