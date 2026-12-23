import Canon.Lemmas.Links3.Proofs.Riemannian.ConformalChange
import Canon.Published3.Riemannian.BiquadraticCurvature
import Canon.Published3.Riemannian.ConformalChange

/-!
# Conformal changes of a metric in coordinates

The metric `e^{2φ} g`, the covariant derivative of the gradient and the tensor by which the
curvature of `e^{2φ} g` differs from that of `g` are the official ones, for all functions `g` and
`φ`.  The numerator of the sectional curvature, read from the value and the first two derivatives of
a metric at a point, is the official one.

## Main results

In the namespace `Published3.Links.ConformalChange`:

* `metric_eq`, `covGrad_eq`: the metric and the covariant derivative of the gradient.
* `tensor_eq`, `raised_eq`: the tensor, with both indices lowered and with one index raised.
* `jetCurvatureForm_metricJet2`: the numerator of the sectional curvature.
-/

namespace Published3.Links.ConformalChange

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ)

/-- **The conformally changed metric** `e^{2φ} g` is the official one. -/
theorem metric_eq :
    Riemannian.ConformalChange.metric g φ = Published3.Riemannian.conformalMetric g φ :=
  rfl

/-- **The covariant derivative of the gradient** is the official Hessian as an endomorphism. -/
theorem covGrad_eq :
    Riemannian.ConformalChange.covGrad g φ = Published3.Riemannian.hessianEndomorphism g φ := by
  funext y u
  rw [Riemannian.ConformalChange.covGrad, grad_eq_gradient]
  rfl

/-- The value of the differential on the gradient is the square of the length of the gradient, also
where the metric degenerates and the gradient is `0` by convention. -/
theorem fderiv_apply_gradient (y : E) :
    fderiv ℝ φ y (Published3.Riemannian.gradient g φ y) =
      g y (Published3.Riemannian.gradient g φ y) (Published3.Riemannian.gradient g φ y) := by
  by_cases h : (g y).IsInvertible
  · rw [Published3.Riemannian.gradient_eq_inverse, h.self_apply_inverse]
  · simp [Published3.Riemannian.gradient_eq_inverse,
      ContinuousLinearMap.inverse_of_not_isInvertible h]

/-- **The tensor of a conformal change** `∇²φ − dφ ⊗ dφ + ½ |dφ|² g` is the official one. -/
theorem tensor_eq :
    Riemannian.ConformalChange.tensor g φ = Published3.Riemannian.conformalTensor g φ := by
  funext y u v
  rw [Riemannian.ConformalChange.tensor, grad_eq_gradient, fderiv_apply_gradient,
    Published3.Riemannian.conformalTensor, hessian_eq, div_eq_inv_mul, one_div]

/-- **The tensor of a conformal change with one index raised** is the official one. -/
theorem raised_eq :
    Riemannian.ConformalChange.raised g φ = Published3.Riemannian.conformalEndomorphism g φ := by
  funext y u
  rw [Riemannian.ConformalChange.raised, grad_eq_gradient, fderiv_apply_gradient,
    Published3.Riemannian.conformalEndomorphism, covGrad_eq, div_eq_inv_mul, one_div]

/-- **The numerator of the sectional curvature**: for a metric on an open set of a space of finite
dimension, the form read from its value and its first two derivatives at a point is the official
biquadratic form of the curvature. -/
theorem jetCurvatureForm_metricJet2 [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hg : Riemannian.IsMetricOn g U) {y : E} (hy : y ∈ U) (u v : E) :
    Riemannian.jetCurvatureForm (Riemannian.metricJet2 g y) u v =
      Published3.Riemannian.biquadraticCurvature g y u v :=
  (hg.apply_curvature_eq_jet hy u v).symm

end Published3.Links.ConformalChange
