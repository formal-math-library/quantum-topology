/-
Room around a disc of a marked surface whose boundary circle lies on a curve diagram.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.Jordan.ArcChain

/-!
# Room around a disc on a diagram

A local move of a state sum takes place in a closed disc `B` of the surface, and the ambient
isotopies of the move need room on both sides of the boundary circle of `B`: a larger disc `D`
whose boundary circle meets that of `B` exactly in the corners (`MarkedSurface.IsRoom`).  A disc
is thickened to such a disc as soon as its boundary circle is, off the corners, free of marked
points and a line in a planar chart of the surface, and the corners have planar or half-planar
charts.

This file verifies these hypotheses for the two discs of the local moves: the lens of a sweep
(`MarkedSurface.IsSweep`) and a disc whose boundary circle lies on a curve diagram and is crossed
by the rest of the diagram.  Where the rest of the diagram crosses the circle, the circle is the
second axis of a chart; elsewhere the diagram is the circle near the point, the chart of the
diagram is a chart of the circle, and a circle has no crossing
(`MarkedSurface.IsDisk.not_planarAt_cross`).

## Main results

* `MarkedSurface.CrossesAt.planarAt_right`: the second of two sets which cross is a line.
* `MarkedSurface.IsDisk.planarAt_line_of_inter_eq`: the boundary circle of a disc is a line
  where it agrees with a curve diagram.
* `MarkedSurface.IsDisk.planarAt_line_of_crosses`, `MarkedSurface.IsSweep.planarAt_line`: the
  boundary circle of a disc on a diagram, and of the lens of a sweep, is a line off the corners.
* `MarkedSurface.IsRoom.of_thickening`: a thickening of a disc is room around it.
* `MarkedSurface.exists_isRoom_of_crosses_of_thickening`,
  `MarkedSurface.IsSweep.exists_isRoom_of_thickening`: a disc on a diagram, and the lens of a
  sweep, have room as soon as they can be thickened.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Lines and charts from a diagram -/

/-- If the sets `K` and `A` cross at `x`, then `A` is a line in a planar chart at `x`: the chart
of the crossing, turned by a quarter. -/
theorem CrossesAt.planarAt_right {K A : Set S} {x : S} (h : CrossesAt K A x) :
    PlanarAt A x {z | z.im = 0} := by
  obtain ⟨e, hxe, hx0, -, hA⟩ := h
  rw [image_inter_source_eq_iff] at hA
  refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hxe, ?_, ?_⟩
  · simp [hx0]
  · rw [image_inter_source_eq_iff]
    intro y hy
    rw [hA y hy]
    simp

/-- The boundary circle of a closed disc is a line in a planar chart at each of its points
which is not marked and near which the circle agrees with a curve diagram. -/
theorem IsDisk.planarAt_line_of_inter_eq {B C K U : Set S} (hB : IsDisk B C)
    (hK : IsCurveDiagram M K) (hU : IsOpen U) {x : S} (hxU : x ∈ U) (hxC : x ∈ C) (hxM : x ∉ M)
    (hKC : K ∩ U = C ∩ U) : PlanarAt C x {z | z.im = 0} := by
  have hxK : x ∈ K := (hKC.symm ▸ (⟨hxC, hxU⟩ : x ∈ C ∩ U) : x ∈ K ∩ U).1
  rcases hK.unmarked x hxK hxM with h | h
  · exact h.of_inter_eq hU hxU hKC
  · exact (hB.not_planarAt_cross x (h.of_inter_eq hU hxU hKC)).elim

/-- A point of a curve diagram has a planar or a half-planar chart of the surface. -/
theorem IsCurveDiagram.exists_chart_of_mem {K : Set S} (hK : IsCurveDiagram M K) {x : S}
    (hx : x ∈ K) : (∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) ∨
      ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source := by
  by_cases hxM : x ∈ M
  · obtain ⟨dirs, -, -, ⟨e, he, -⟩ | ⟨-, e, he, -⟩⟩ := hK.marked x hx hxM
    · exact Or.inl ⟨e, he⟩
    · exact Or.inr ⟨e, he⟩
  · rcases hK.unmarked x hx hxM with ⟨e, he, -⟩ | ⟨e, he, -⟩ <;> exact Or.inl ⟨e, he⟩

/-! ### The boundary circle off the corners -/

/-- The boundary circle `C` of a closed disc, the union of `C` with a closed set `K₀` being a
curve diagram which `K₀` and `C` cross off the set `F` of corners, is a line in a planar chart at
each of its points which is neither a corner nor marked. -/
theorem IsDisk.planarAt_line_of_crosses {B C K₀ F : Set S} (hB : IsDisk B C)
    (hK₀ : IsClosed K₀) (hcross : ∀ x ∈ K₀ ∩ C, x ∉ F → CrossesAt K₀ C x)
    (hd : IsCurveDiagram M (K₀ ∪ C)) {x : S} (hxC : x ∈ C) (hxF : x ∉ F) (hxM : x ∉ M) :
    PlanarAt C x {z | z.im = 0} := by
  by_cases hxK : x ∈ K₀
  · exact (hcross x ⟨hxK, hxC⟩ hxF).planarAt_right
  · refine hB.planarAt_line_of_inter_eq hd hK₀.isOpen_compl hxK hxC hxM ?_
    ext y
    simp only [mem_inter_iff, mem_union, mem_compl_iff]
    tauto

/-- The boundary circle of the lens of a sweep is a line in a planar chart at each of its points
other than the two corners. -/
theorem IsSweep.planarAt_line [T2Space S] {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b) {x : S} (hx : x ∈ α ∪ β) (hxa : x ≠ a) (hxb : x ≠ b) :
    PlanarAt (α ∪ β) x {z | z.im = 0} := by
  by_cases hxK : x ∈ K₀
  · exact (h.crosses x ⟨hxK, hx⟩ hxa hxb).planarAt_right
  · have hCB : α ∪ β ⊆ B := by
      obtain ⟨f, -, hfB, hfC⟩ := h.disk
      rw [← hfB, ← hfC]
      exact image_subset_range _ _
    have hxM : x ∉ M := fun hxM => by
      rcases h.marked ⟨hCB hx, hxM⟩ with rfl | rfl
      · exact hxa rfl
      · exact hxb rfl
    have hαβ : ∀ y, y ∈ α → y ∈ β → y = a ∨ y = b := fun y hyα hyβ => by
      have hy : y ∈ α ∩ β := ⟨hyα, hyβ⟩
      rw [h.inter] at hy
      exact hy
    rcases hx with hxα | hxβ
    · have hxβ : x ∉ β := fun hxβ => (hαβ x hxα hxβ).elim hxa hxb
      refine h.disk.planarAt_line_of_inter_eq h.diagram_left
        (h.closed.union h.right.isClosed).isOpen_compl (by simp [hxK, hxβ]) (Or.inl hxα) hxM ?_
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto
    · have hxα : x ∉ α := fun hxα => (hαβ x hxα hxβ).elim hxa hxb
      refine h.disk.planarAt_line_of_inter_eq h.diagram_right
        (h.closed.union h.left.isClosed).isOpen_compl (by simp [hxK, hxα]) (Or.inr hxβ) hxM ?_
      ext y
      simp only [mem_inter_iff, mem_union, mem_compl_iff]
      tauto

/-! ### Room from a thickening -/

/-- A thickening of a disc is room around it: a disc `D` with open interior which contains the
disc `B`, whose boundary circle meets that of `B` exactly in the set `F`, and all of whose marked
points lie in `B`, is room around `B` with corners `F`, if the marked points of the boundary
circle of `B` are corners. -/
theorem IsRoom.of_thickening {D C' B C F : Set S} (hD : IsDisk D C') (hDo : IsOpen (D \ C'))
    (hBD : B ⊆ D) (hCC : C ∩ C' = F) (hDM : D ∩ M ⊆ B) (hCM : C ∩ M ⊆ F) :
    IsRoom M D C' B C F where
  disk := hD
  isOpen := hDo
  subset := hBD
  boundary := hCC
  marked x hx := by
    by_cases hxC : x ∈ C
    · exact Or.inr (hCM ⟨hxC, hx.2⟩)
    · exact Or.inl ⟨hDM hx, hxC⟩

/-- A disc whose boundary circle lies on a curve diagram, the marked points of the circle being
among the corners `F`, has room, if it has a thickening as soon as its boundary circle is a line
without marked points off the corners and the corners have charts of the surface. -/
theorem exists_isRoom_of_crosses_of_thickening {B C K₀ F : Set S} (hB : IsDisk B C)
    (hK₀ : IsClosed K₀) (hFC : F ⊆ C) (hCM : C ∩ M ⊆ F)
    (hcross : ∀ x ∈ K₀ ∩ C, x ∉ F → CrossesAt K₀ C x) (hd : IsCurveDiagram M (K₀ ∪ C))
    (hthick : (∀ x ∈ C, x ∉ F → x ∉ M ∧ PlanarAt C x {z | z.im = 0}) →
      (∀ x ∈ F, (∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) ∨
        ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source) →
      ∃ D C' : Set S, IsDisk D C' ∧ IsOpen (D \ C') ∧ B ⊆ D ∧ C ∩ C' = F ∧ D ∩ M ⊆ B) :
    ∃ D C' : Set S, IsRoom M D C' B C F := by
  obtain ⟨D, C', hD, hDo, hBD, hCC, hDM⟩ := hthick
    (fun x hxC hxF => by
      have hxM : x ∉ M := fun hxM => hxF (hCM ⟨hxC, hxM⟩)
      exact ⟨hxM, hB.planarAt_line_of_crosses hK₀ hcross hd hxC hxF hxM⟩)
    fun x hxF => hd.exists_chart_of_mem (Or.inr (hFC hxF))
  exact ⟨D, C', IsRoom.of_thickening hD hDo hBD hCC hDM hCM⟩

/-- The lens of a sweep has room, if it has a thickening as soon as its boundary circle is a
line without marked points off the two corners and the corners have charts of the surface. -/
theorem IsSweep.exists_isRoom_of_thickening [T2Space S] {B K₀ α β : Set S} {a b : S}
    (h : IsSweep M B K₀ α β a b)
    (hthick : (∀ x ∈ α ∪ β, x ∉ ({a, b} : Set S) → x ∉ M ∧ PlanarAt (α ∪ β) x {z | z.im = 0}) →
      (∀ x ∈ ({a, b} : Set S), (∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source) ∨
        ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source) →
      ∃ D C' : Set S, IsDisk D C' ∧ IsOpen (D \ C') ∧ B ⊆ D ∧ (α ∪ β) ∩ C' = {a, b} ∧
        D ∩ M ⊆ B) :
    ∃ D C : Set S, IsRoom M D C B (α ∪ β) {a, b} := by
  have hCB : α ∪ β ⊆ B := by
    obtain ⟨f, -, hfB, hfC⟩ := h.disk
    rw [← hfB, ← hfC]
    exact image_subset_range _ _
  have hCM : (α ∪ β) ∩ M ⊆ {a, b} := fun x hx => h.marked ⟨hCB hx.1, hx.2⟩
  obtain ⟨D, C', hD, hDo, hBD, hCC, hDM⟩ := hthick
    (fun x hx hxF => by
      have hxa : x ≠ a := fun hxa => hxF (Or.inl hxa)
      have hxb : x ≠ b := fun hxb => hxF (Or.inr hxb)
      exact ⟨fun hxM => hxF (hCM ⟨hx, hxM⟩), h.planarAt_line hx hxa hxb⟩)
    fun x hxF => by
      rcases hxF with rfl | rfl
      · exact h.diagram_left.exists_chart_of_mem (Or.inr h.left.left_mem)
      · exact h.diagram_left.exists_chart_of_mem (Or.inr h.left.right_mem)
  exact ⟨D, C', IsRoom.of_thickening hD hDo hBD hCC hDM hCM⟩

end MarkedSurface
