/-
The manifold under a bifold atlas is locally path connected.
-/
import Canon.InstantonFloer.Webs.Bifold
import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths in the manifold under a bifold

## Main result

* `Supplements.StrongMarking.locallyPathConnectedSpace`
-/

open scoped Manifold Topology
open Set Filter InstantonWeb

namespace Supplements.StrongMarking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- The manifold under a bifold atlas is locally path connected: the images of balls are. -/
theorem locallyPathConnectedSpace (A : BifoldAtlas n I M S) : LocallyPathConnectedSpace M := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun m U hU hm => ?_
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (((A.continuousOn_chart i).isOpen_inter_preimage
    (A.isOpen_domain i) hU).mem_nhds ⟨hx, hm⟩)
  have hxr : A.chart i x ∈ A.chart i '' Metric.ball x r := ⟨x, Metric.mem_ball_self hr, rfl⟩
  exact mem_of_superset ((A.isOpen_image i _ Metric.isOpen_ball fun y hy => (h hy).1).mem_nhds hxr)
    ((((convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩).image'
      ((A.continuousOn_chart i).mono fun y hy => (h hy).1)).subset_pathComponentIn hxr
        (image_subset_iff.2 fun y hy => (h hy).2))

end Supplements.StrongMarking
