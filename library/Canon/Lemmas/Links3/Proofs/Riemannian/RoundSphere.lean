/-
The round metric of the sphere in the proofs on spherical space forms.
-/
import Canon.Lemmas.Manifold.SegmentMetric
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published3.Riemannian.RoundSphere

/-!
# The round metric of the unit sphere

The proofs about Ricci flow glue the round metric of the unit sphere from its forms in the charts.
It is the official metric, which is defined by the derivative of the inclusion.

## Main result

* `Published3.Links.sphereRoundMetric_eq_roundMetric`
-/

namespace Published3.Links

/-- The metric that is glued from the charts of the sphere is the official round metric. -/
theorem sphereRoundMetric_eq_roundMetric (n : ℕ) :
    _root_.Riemannian.sphereRoundMetric n = Riemannian.roundMetric n :=
  Manifold.metric_ext fun x v w => _root_.Riemannian.sphereRoundMetric_inner n x v w

end Published3.Links
