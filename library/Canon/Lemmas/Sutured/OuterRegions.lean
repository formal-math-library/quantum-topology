/-
Outer regions are open.
-/
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# Outer regions are open

The regions of a balanced diagram that meet the boundary are open.
-/

open Set Function Filter Topology Metric
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The points in regions that reach the boundary form an open set. -/
theorem isOpen_outerRegions : IsOpen D.outerRegions := by
  have : T2Space D.Surface := D.t2Space_surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hC : IsClosed (circleSet D.lower ∪ circleSet D.upper) :=
    (isCompact_iUnion fun i =>
      isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed.union
      (isCompact_iUnion fun j =>
        isCompact_range (D.upper_isSmoothEmbedding j).isEmbedding.continuous).isClosed
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hreach⟩ => ?_
  filter_upwards [hC.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)]
    with x hx
  exact ⟨connectedComponentIn_subset _ _ hx, by rwa [← connectedComponentIn_eq hx]⟩

end Sutured.BalancedDiagram

end
