/-
The boundary of a surface of finite type is compact.
-/
import Canon.Lemmas.Surface.InteriorType

/-!
# The boundary of a surface of finite type

The points of a surface of type `(g, n, p)` that are not planar form `n` circles, so they form a
compact set; for a manifold they are the boundary points.

## Main statement

* `Surface.IsOfType.isCompact_boundary`.
-/

open Set Metric Topology

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The boundary of a manifold of dimension two of type `(g, n, p)` is compact. -/
theorem IsOfType.isCompact_boundary {g n p : ℕ} (h : IsOfType S g n p)
    (hE : Module.finrank ℝ E = 2) : IsCompact (I.boundary S) := by
  classical
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  rw [boundary_eq_setOf_not_isPlanarAt I hE]
  have : CompactSpace ↥(⋃ j, D j '' sphere 0 1) :=
    isCompact_iff_compactSpace.1
      (isCompact_iUnion fun j => (isCompact_sphere _ _).image (hD j).continuous)
  refine isCompact_iff_compactSpace.2 ?_
  exact ((nonplanarHomeomorph e).trans (nonplanarHomeomorphCircles D (P : Set (standard g))
    (fun x => StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP)).symm.compactSpace

end Surface
