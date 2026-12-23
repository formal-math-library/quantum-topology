/-
Interior points of manifolds with boundary are collapsible.
-/
import Canon.Lemmas.FundamentalGroup.PointPush
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points of manifolds with boundary

## Main results

* `Supplements.GraphHQFT.isCollapsible_of_isInteriorPoint`: some neighbourhood of an interior
  point can be collapsed to it, in any open set.
-/

open Set Metric TopologicalSpace
open scoped Manifold

noncomputable section

namespace Supplements.GraphHQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A point with a chart in a vector space is collapsible. -/
theorem isCollapsible_of_openPartialHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : OpenPartialHomeomorph X E) {x : X} (hx : x ∈ e.source) : IsCollapsible x := by
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds (e.map_source hx))
  refine isCollapsible_of_chart e hx hε hb ?_
  rw [← e.symm_image_eq_source_inter_preimage hb]
  exact ((isCompact_closedBall _ _).image_of_continuousOn (e.symm.continuousOn.mono hb)).isClosed

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The chart at a point, on the points that it carries to the interior. -/
def interiorChart (p : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := ((extChartAt I p).symm.restr (interior (range I))).symm
  open_source := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    isOpen_interior
  open_target := by
    have h : (extChartAt I p).target ∩ interior (range I) =
        I.symm ⁻¹' (chartAt H p).target ∩ interior (range I) := by
      rw [extChartAt_target, inter_assoc, inter_eq_right.2 interior_subset]
    exact (congrArg IsOpen h).mpr
      (((chartAt H p).open_target.preimage I.continuous_symm).inter isOpen_interior)
  continuousOn_toFun := (continuousOn_extChartAt p).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm p).mono inter_subset_left

theorem isCollapsible_of_isInteriorPoint [T2Space M] {U : Opens M} (p : U)
    (hp : I.IsInteriorPoint (p : M)) : IsCollapsible p :=
  isCollapsible_of_openPartialHomeomorph ((interiorChart I (p : M)).subtypeRestr ⟨p⟩) <| by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨mem_extChartAt_source p.1, hp⟩

end Supplements.GraphHQFT

end
