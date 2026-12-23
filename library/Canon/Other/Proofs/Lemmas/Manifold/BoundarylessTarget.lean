import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Chart targets in manifolds without boundary

In a manifold without boundary the targets of the preferred extended charts are open, also when
the model with corners has a boundary.
-/

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- In a manifold without boundary the targets of the preferred charts are open. -/
theorem isOpen_extChartAt_target_of_boundaryless (x : M) : IsOpen (extChartAt I x).target := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  have hp' : p ∈ interior (range I) := by
    have hy : (extChartAt I x).symm p ∈ (chartAt H x).source := by
      simpa [extChartAt_source] using (extChartAt I x).map_target hp
    have hi : I.IsInteriorPoint ((extChartAt I x).symm p) := BoundarylessManifold.isInteriorPoint
    rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hy] at hi
    have he := (extChartAt I x).right_inv hp
    simp [extChartAt] at hi he
    rw [he] at hi
    exact hi.1
  rw [extChartAt_target] at hp ⊢
  exact inter_mem ((I.continuous_symm.isOpen_preimage _ (chartAt H x).open_target).mem_nhds hp.1)
    (mem_of_superset (isOpen_interior.mem_nhds hp') interior_subset)

end Canon
