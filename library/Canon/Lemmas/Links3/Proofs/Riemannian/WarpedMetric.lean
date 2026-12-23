import Canon.Published3.Riemannian.WarpedMetric
import Canon.Riemannian.Witnesses

/-!
# Doubly warped metrics

The proofs say by a predicate on fields of bilinear forms on `ℝ³` that a field is the metric
`dr² + f(r)² dμ² + h(r)² dλ²`. Exactly one field satisfies it: the official metric.

## Main results

* `Published3.Links.WarpedMetric.isWarped_iff`
-/

namespace Published3.Links.WarpedMetric

/-- **Doubly warped metrics.** A field of bilinear forms is the metric `dr² + f(r)² dμ² + h(r)² dλ²`
in the sense of the proofs exactly when it is the official one. -/
theorem isWarped_iff (f h : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
    _root_.Riemannian.IsWarped f h g ↔ g = Riemannian.warpedMetric f h := by
  have key (y u v : EuclideanSpace ℝ (Fin 3)) : Riemannian.warpedMetric f h y u v =
      u 0 * v 0 + f (y 0) ^ 2 * (u 1 * v 1) + h (y 0) ^ 2 * (u 2 * v 2) := by
    simp [Riemannian.warpedMetric]
  refine ⟨fun hg => ?_, ?_⟩
  · ext y u v
    rw [hg, key]
  · rintro rfl
    exact key

end Published3.Links.WarpedMetric
