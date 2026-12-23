import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts

namespace Manifold.BoundaryChart.NegatedCharts

open scoped Manifold ContDiff

open Manifold Manifold.BoundaryStatement

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

variable (n M) in
/-- The restricted charts of `∂M`, each followed by `z ↦ -z`, with the atlas of these charts. -/
@[instance_reducible] noncomputable def negatedChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M) where
  atlas := Set.range fun y : (𝓡∂ n).boundary M =>
    (BoundaryChart.boundaryChart y.1 y).transHomeomorph
      (Homeomorph.neg (EuclideanSpace ℝ (Fin (n - 1))))
  chartAt y := (BoundaryChart.boundaryChart y.1 y).transHomeomorph
    (Homeomorph.neg (EuclideanSpace ℝ (Fin (n - 1))))
  mem_chart_source y := mem_chart_source (EuclideanHalfSpace n) y.1
  chart_mem_atlas y := Set.mem_range_self y

/-- The negated charts are not the restricted charts when some boundary point `y` has a nonzero
coordinate in its own restricted chart. -/
theorem not_chartsRestrict_negatedChartedSpace (y : (𝓡∂ n).boundary M)
    (hy : boundaryChartFun y.1 y ≠ 0) :
    ¬ ChartsRestrict (n := n) (M := M) (negatedChartedSpace n M) := by
  intro h
  have h1 := (h.1 y).2 y ((negatedChartedSpace n M).mem_chart_source y)
  change -(boundaryChartFun y.1 y) = boundaryChartFun y.1 y at h1
  apply hy
  have h2 : (2 : ℝ) • boundaryChartFun y.1 y = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Manifold.BoundaryChart.NegatedCharts

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
