import Canon.Lemmas.Riemannian.Coordinate.LineProduct
import Canon.Published3.Riemannian.ProductMetric

/-!
# The product of a metric with a line

The proofs write the metric `h + ds²` on the product with a line in coordinates. It is the official
product of the metric `h` and the metric `ds²` of the line.

## Main results

* `Published3.Links.lineProduct_eq_productMetric`
-/

namespace Published3.Links

/-- **Products with a line.** The product of a metric with a line is the product of this metric and
the standard metric of the line, the multiplication of real numbers. -/
theorem lineProduct_eq_productMetric {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : (F × ℝ) ≃L[ℝ] E)
    (h : F → F →L[ℝ] F →L[ℝ] ℝ) :
    _root_.Riemannian.lineProduct L h =
      Riemannian.productMetric h (fun _ => ContinuousLinearMap.mul ℝ ℝ) L.symm := by
  ext w u v
  simp [_root_.Riemannian.lineProduct, Riemannian.productMetric]

end Published3.Links
