/-
A boundary pattern as a finite graph.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.SimpleCurves
import Canon.Published5.BoundaryPattern

/-!
# Boundary patterns as finite graphs

The vertices of a boundary pattern are the points at which it is no line.  There are finitely many,
and with them as marked points the pattern is a curve diagram without crossings.  Hence it consists
of finitely many simple closed curves and of finitely many edges between vertices.

## Main results

* `Published5.IsBoundaryPattern.finite_vertices`
* `Published5.IsBoundaryPattern.isCurveDiagram`
* `Published5.IsBoundaryPattern.not_isCrossing`
-/

open Set Topology MarkedSurface

namespace Published5

variable {S : Type*} [TopologicalSpace S] {P : Set S}

/-- The vertices of a pattern: its points at which it is not a line in a planar chart. -/
def vertices (P : Set S) : Set S := {x | x ∈ P ∧ ¬ PlanarAt P x {z | z.im = 0}}

/-- In a chart in which a pattern is a star, only the centre can be a vertex. -/
theorem apply_eq_zero_of_mem_vertices {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (e : OpenPartialHomeomorph S ℂ)
    (he : e '' (P ∩ e.source) = MarkedSurface.star dirs ∩ e.target) {y : S} (hy : y ∈ vertices P)
    (hye : y ∈ e.source) : e y = 0 := by
  by_contra h0
  exact hy.2 (planarAt_line_of_star hdirs e ((image_inter_source_eq_iff e).1 he) hye hy.1 h0)

/-- The vertices of a pattern are isolated from one another. -/
theorem exists_isOpen_inter_vertices_subset {x : S} {dirs : Finset ℂ}
    (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) (h : PlanarAt P x (MarkedSurface.star dirs)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ vertices P ⊆ {x} := by
  obtain ⟨e, hxe, hx0, he⟩ := h
  refine ⟨e.source, e.open_source, hxe, fun y hy => e.injOn hy.1 hxe ?_⟩
  rw [hx0, apply_eq_zero_of_mem_vertices hdirs e he hy.2 hy.1]

theorem exists_star (h : IsBoundaryPattern P) {x : S} (hx : x ∈ P) :
    ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      PlanarAt P x (MarkedSurface.star dirs) := by
  rcases h.2 x hx with h | ⟨dirs, hc, hn, h⟩
  · rw [line_eq_rays] at h
    exact ⟨{1, -1}, by simp, by simp, h⟩
  · exact ⟨dirs, Finset.card_pos.1 (by omega), hn, h⟩

/-- A boundary pattern has finitely many vertices. -/
theorem IsBoundaryPattern.finite_vertices (h : IsBoundaryPattern P) : (vertices P).Finite := by
  have hU : ∀ x ∈ P, ∃ U ∈ 𝓝 x, U ∩ vertices P ⊆ {x} := fun x hx => by
    obtain ⟨dirs, -, hn, hs⟩ := exists_star h hx
    obtain ⟨U, hU, hxU, hv⟩ := exists_isOpen_inter_vertices_subset hn hs
    exact ⟨U, hU.mem_nhds hxU, hv⟩
  choose! U hU hv using hU
  obtain ⟨t, ht, hcov⟩ := h.1.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx.1)
  exact hv y (ht y hy) ⟨hxy, hx⟩ ▸ hy

/-- With its vertices as marked points a boundary pattern is a curve diagram. -/
theorem IsBoundaryPattern.isCurveDiagram (h : IsBoundaryPattern P) :
    IsCurveDiagram (vertices P) P where
  isCompact := h.1
  unmarked x hx hxv := Or.inl (by_contra fun hl => hxv ⟨hx, hl⟩)
  marked x hx _ := by
    obtain ⟨dirs, hne, hn, hs⟩ := exists_star h hx
    exact ⟨dirs, hne, hn, Or.inl hs⟩
  finite_marked := h.finite_vertices.inter_of_right _

/-- A boundary pattern has no crossings. -/
theorem IsBoundaryPattern.not_isCrossing (p : S) : ¬ IsCrossing (vertices P) P p := by
  rintro ⟨hp, hpv, hc⟩
  exact (by_contra fun hl => hpv ⟨hp, hl⟩ : PlanarAt P p {z | z.im = 0}).not_cross hc

end Published5
