/-
The curvature tensor of a metric as a trilinear map.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Published3.Riemannian.ConnectionCurvature

/-!
# The curvature of a metric as a trilinear map

`Riemannian.curvatureLM` is the curvature tensor of a metric in coordinates as a trilinear map.  Its
values are those of the curvature tensor of the Levi-Civita connection, whose symbols are the
Christoffel symbols of the metric.

## Main results

* `Published3.Links.CurvatureMap.curvatureLM_eq`.
-/

namespace Published3.Links.CurvatureMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The trilinear curvature map of a metric** has the values of the curvature tensor of its
Levi-Civita connection. -/
theorem curvatureLM_eq {m : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}
    (hm : Riemannian.IsMetricOn m U) (hy : y ∈ U) (u v w : E) :
    Riemannian.curvatureLM hm hy u v w =
      Riemannian.connectionCurvature (_root_.Riemannian.christoffel m) y u v w :=
  rfl

end Published3.Links.CurvatureMap
