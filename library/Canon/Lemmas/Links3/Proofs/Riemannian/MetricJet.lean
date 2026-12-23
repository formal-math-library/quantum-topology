import Canon.Lemmas.Riemannian.Surgery.Metric.CurvatureStability

/-!
# Christoffel symbols of the jet of a metric

Some proofs compute the Christoffel symbols of a metric from its value and its first derivative at a
point. Every such pair belongs to a metric, and the symbols are the official ones of the metric.

## Main results

* `Published3.Links.MetricJet.jetChristoffel_metricJet2`: the symbols computed from the jet of a
  metric are the official ones.
* `Published3.Links.MetricJet.jetChristoffel_eq_christoffel_affine`: the symbols of an arbitrary jet
  are the official ones of a metric with this value and derivative.
-/

set_option maxSynthPendingDepth 5

namespace Published3.Links.MetricJet

open _root_.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Christoffel symbols of a jet.** Computed from the value and the derivative of a metric at a
point, they are the official Christoffel symbols of the metric there. -/
theorem jetChristoffel_metricJet2 (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    jetChristoffel (metricJet2 g y) u v = christoffel g y u v :=
  rfl

/-- **Christoffel symbols of an arbitrary jet.** They are the official symbols at the origin of the
affine family of forms with the value and the first derivative of the jet. -/
theorem jetChristoffel_eq_christoffel_affine (J : MetricJet2 E) (u v : E) :
    jetChristoffel J u v = christoffel (fun z => J.1 + J.2.1 z) 0 u v := by
  have h : fderiv ℝ (fun z => J.1 + J.2.1 z) 0 = J.2.1 :=
    (HasFDerivAt.const_add J.1 (J.2.1.hasFDerivAt (x := (0 : E)))).fderiv
  have h0 : J.1 + J.2.1 0 = J.1 := by rw [map_zero, add_zero]
  simp only [jetChristoffel, christoffel, jetChristoffelLower, christoffelLower, h, h0]

end Published3.Links.MetricJet
