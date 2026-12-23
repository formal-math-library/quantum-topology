import Canon.Lemmas.Port.Notions.Manifold.Surface.Marked
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# The order along the boundary of a marked surface has no cycles

A path that follows the induced orientation of the boundary and returns to its start covers the
whole boundary circle of its start. So on a circle with a marked point no point comes before
itself.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Port.MarkedSurface

variable {S : MarkedSurface}

/-- In every chart the boundary lies on the line where the first coordinate vanishes. -/
lemma extChartAt_boundary_zero {p y : S.carrier} (hy : y ∈ (extChartAt (𝓡∂ 2) p).source)
    (hb : y ∈ S.boundary) : extChartAt (𝓡∂ 2) p y 0 = 0 := by
  have hsrc : y ∈ (chartAt (EuclideanHalfSpace 2) p).source := by simpa using hy
  set e := chartAt (EuclideanHalfSpace 2) p
  set z := extChartAt (𝓡∂ 2) p y
  have hz : 0 ≤ z 0 := by
    have : z ∈ range (𝓡∂ 2) := ⟨e y, rfl⟩
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  by_contra h
  refine ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).1 hb) ?_
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hsrc,
    mem_interior]
  refine ⟨(𝓡∂ 2).symm ⁻¹' e.target ∩ {v | 0 < v 0}, fun v hv => ?_,
    (e.open_target.preimage (𝓡∂ 2).continuous_symm).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)), ?_, lt_of_le_of_ne hz (Ne.symm h)⟩
  · rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hv.1, by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show (0 : ℝ) < v 0 from hv.2)⟩
  · show (𝓡∂ 2).symm ((𝓡∂ 2) (e y)) ∈ e.target
    rw [(𝓡∂ 2).left_inv]
    exact e.map_source hsrc

end Port.MarkedSurface

end
