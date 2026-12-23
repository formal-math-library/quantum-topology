import Canon.Skein.Module

/-!
# Norms of the points of the two strips of a crossing

* `Skein.KauffmanSphere.norm_sq_overStrip`: on the core of the upper strip.
* `Skein.KauffmanSphere.norm_sq_underStrip`: on the core of the lower strip.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology NNReal

noncomputable section

namespace Skein

namespace KauffmanSphere

theorem norm_sq_overStrip (t : ℝ) : ‖overStrip (t, 0)‖ ^ 2 = t ^ 2 + hill t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [overStrip]

theorem norm_sq_underStrip (t : ℝ) : ‖underStrip (t, 0)‖ ^ 2 = t ^ 2 + hill t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [underStrip]

end KauffmanSphere

end Skein
