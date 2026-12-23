/-
Tangles in a disc: sweeps and closed sets crossing a circle are tangles; crossings.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.StateSum.Reduction
import Canon.Lemmas.MarkedSurface.CrossChartChange
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.Numbering.Basic

/-!
# Tangles in a disc: first properties

The local moves of a state sum take place in a closed disc `B` through which the rest `K₀` of
the diagram passes as a tangle (`MarkedSurface.IsDiskTangle`).  This file shows that the two
situations in which the moves are used give tangles, that a tangle has finitely many crossings
inside the disc, and that the crossing condition can be checked from the two sides of the
boundary circle.

## Main results

* `MarkedSurface.IsSweep.isDiskTangle`: the rest of the diagram of a sweep is a tangle in the
  lens, with the two corners; `MarkedSurface.IsSweep.symm`, `MarkedSurface.IsSweep.reverse`:
  a sweep with the arcs, or with the corners, exchanged.
* `MarkedSurface.isDiskTangle_of_crosses`: a closed set that crosses the boundary circle of a
  disc off finitely many corners, the union being a curve diagram, is a tangle in the disc.
* `MarkedSurface.IsDiskTangle.finite_tangleCrossings`: a tangle has finitely many crossings
  inside the disc.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Crossing sets -/

/-- The union of two sets that cross at a point is a cross in a planar chart at the point. -/
theorem CrossesAt.planarAt_union {K A : Set S} {x : S} (h : CrossesAt K A x) :
    PlanarAt (K ∪ A) x cross := by
  obtain ⟨e, hx, hx0, hK, hA⟩ := h
  rw [image_inter_source_eq_iff] at hK hA
  refine ⟨e, hx, hx0, ?_⟩
  rw [image_inter_source_eq_iff]
  intro y hy
  rw [mem_union, hK y hy, hA y hy]
  exact or_comm

/-- A curve diagram is a cross in a planar chart at finitely many points only: its crossings
and some of its marked points. -/
theorem IsCurveDiagram.finite_setOf_planarAt_cross {K : Set S} (h : IsCurveDiagram M K) :
    {x : S | PlanarAt K x cross}.Finite := by
  refine (h.finite_crossings.union h.finite_marked).subset fun x hx => ?_
  by_cases hxM : x ∈ M
  · exact Or.inr ⟨hx.mem_of_zero_mem (Or.inl Complex.zero_re), hxM⟩
  · exact Or.inl ⟨hx.mem_of_zero_mem (Or.inl Complex.zero_re), hxM, hx⟩

/-! ### Sweeps -/

section Sweep

variable {B K₀ α β : Set S} {a b : S}

/-- A sweep with the two arcs exchanged. -/
theorem IsSweep.symm (h : IsSweep M B K₀ α β a b) : IsSweep M B K₀ β α a b where
  disk := by rw [union_comm]; exact h.disk
  isOpen := by rw [union_comm]; exact h.isOpen
  marked := h.marked
  left := h.right
  right := h.left
  inter := by rw [inter_comm]; exact h.inter
  closed := h.closed
  crosses := by rw [union_comm]; exact h.crosses
  diagram_left := h.diagram_right
  diagram_right := h.diagram_left

/-- A sweep with the two corners exchanged. -/
theorem IsSweep.reverse (h : IsSweep M B K₀ α β a b) : IsSweep M B K₀ α β b a where
  disk := h.disk
  isOpen := h.isOpen
  marked := by rw [pair_comm]; exact h.marked
  left := h.left.symm
  right := h.right.symm
  inter := by rw [pair_comm]; exact h.inter
  closed := h.closed
  crosses := fun x hx hxb hxa => h.crosses x hx hxa hxb
  diagram_left := h.diagram_left
  diagram_right := h.diagram_right

/-- At a point of the first arc of a sweep other than the corners where the rest of the diagram
meets the arc, the diagram before the sweep is a cross in a planar chart. -/
theorem IsSweep.planarAt_cross_left [T2Space S] (h : IsSweep M B K₀ α β a b) {x : S}
    (hxK : x ∈ K₀) (hxα : x ∈ α) (hxa : x ≠ a) (hxb : x ≠ b) : PlanarAt (K₀ ∪ α) x cross := by
  have hxβ : x ∉ β := fun hxβ => by
    have h1 : x ∈ ({a, b} : Set S) := h.inter ▸ ⟨hxα, hxβ⟩
    rcases h1 with h1 | h1
    · exact hxa h1
    · exact hxb h1
  refine (h.crosses x ⟨hxK, Or.inl hxα⟩ hxa hxb).planarAt_union.of_inter_eq
    h.right.isCompact.isClosed.isOpen_compl hxβ ?_
  ext y
  simp only [mem_inter_iff, mem_union, mem_compl_iff]
  tauto

/-- The rest of the diagram of a sweep is a tangle in the lens, with the two
corners. -/
theorem IsSweep.isDiskTangle [T2Space S] (h : IsSweep M B K₀ α β a b) :
    IsDiskTangle M B (α ∪ β) K₀ {a, b} where
  disk := h.disk
  isOpen := h.isOpen
  closed := h.closed
  finite_corners := (finite_singleton b).insert a
  finite_inter := by
    refine (((finite_singleton b).insert a).union
      (h.diagram_left.finite_setOf_planarAt_cross.union
        h.diagram_right.finite_setOf_planarAt_cross)).subset ?_
    rintro x ⟨hxK, hx⟩
    by_cases hxa : x = a
    · exact Or.inl (Or.inl hxa)
    by_cases hxb : x = b
    · exact Or.inl (Or.inr hxb)
    rcases hx with hx | hx
    · exact Or.inr (Or.inl (h.planarAt_cross_left hxK hx hxa hxb))
    · exact Or.inr (Or.inr (h.symm.planarAt_cross_left hxK hx hxa hxb))
  crosses := fun x hx hxF => h.crosses x hx (fun h1 => hxF (Or.inl h1)) fun h1 => hxF (Or.inr h1)
  diagram := by
    refine ⟨K₀ ∪ α, h.diagram_left, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto

end Sweep

/-! ### A closed set crossing the boundary circle of a disc -/

/-- A closed set that crosses the boundary circle of a disc off a finite set `F`
of corners, the union being a curve diagram, is a tangle in the disc. -/
theorem isDiskTangle_of_crosses {B C K₀ F : Set S} (hB : IsDisk B C) (hBo : IsOpen (B \ C))
    (hK₀ : IsClosed K₀) (hF : F.Finite) (hcross : ∀ x ∈ K₀ ∩ C, x ∉ F → CrossesAt K₀ C x)
    (hd : IsCurveDiagram M (K₀ ∪ C)) : IsDiskTangle M B C K₀ F where
  disk := hB
  isOpen := hBo
  closed := hK₀
  finite_corners := hF
  finite_inter := by
    refine (hF.union hd.finite_setOf_planarAt_cross).subset fun x hx => ?_
    by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · exact Or.inr (hcross x hx hxF).planarAt_union
  crosses := hcross
  diagram := by
    refine ⟨K₀ ∪ C, hd, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    tauto

/-! ### Finiteness -/

/-- A tangle in a disc has finitely many crossings inside the disc: they are crossings of a
curve diagram. -/
theorem IsDiskTangle.finite_tangleCrossings {B Γ K₀ F : Set S} (h : IsDiskTangle M B Γ K₀ F) :
    (tangleCrossings M B Γ K₀).Finite := by
  obtain ⟨K, hK, hKeq⟩ := h.diagram
  refine hK.finite_crossings.subset fun x hx => ?_
  have hc : PlanarAt K x cross := hx.2.2.of_inter_eq h.isOpen hx.1 hKeq.symm
  exact ⟨hc.mem_of_zero_mem (Or.inl Complex.zero_re), hx.2.1, hc⟩

end MarkedSurface
