import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord

/-!
# A band on every interior edge

Choosing for every interior edge one of its two sides and a band along it gives bands that meet
only their own edges and not one another.

## Main declarations

* `Canon.IdealTriangulation.EdgeBands`
* `Canon.IdealTriangulation.exists_edgeBands`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The interior edges. -/
abbrev InteriorEdge : Type := {e : Fin T.numEdges // (T.edge e).IsInterior}

/-- A band along a chosen side of every interior edge. -/
structure EdgeBands where
  /-- The chosen side. -/
  side : T.InteriorEdge → Fin T.numFaces × Fin 3
  side_eq : ∀ e, T.side (side e).1 (side e).2 = e.1
  /-- The band. -/
  band : ∀ e, T.SideBand (side e)

/-- Bands exist on all interior edges. -/
theorem exists_edgeBands : Nonempty T.EdgeBands := by
  choose p hp using fun e : T.InteriorEdge => T.exists_side_eq e.1
  choose B hB using fun e : T.InteriorEdge => T.exists_sideBand (p := p e)
    (show (T.edge (T.side (p e).1 (p e).2)).IsInterior by rw [hp e]; exact e.2)
    isOpen_univ (subset_univ _)
  exact ⟨⟨p, hp, B⟩⟩

namespace EdgeBands

variable {T} (β : T.EdgeBands)

/-- The band of an edge meets it along the middle line. -/
lemma mem_inner_iff (e : T.InteriorEdge) (z : ℝ × ℝ) :
    (β.band e).toFun z ∈ (T.edge e.1).inner ↔ z.2 = 0 := by
  rw [← β.side_eq e]
  exact (β.band e).mem_inner_iff z

/-- A band meets no other edge. -/
lemma eq_of_mem_inner {e : T.InteriorEdge} {z : ℝ × ℝ} {e' : Fin T.numEdges}
    (h : (β.band e).toFun z ∈ (T.edge e').inner) : e' = e.1 :=
  ((β.band e).eq_of_mem_inner h).trans (β.side_eq e)

/-- An interior edge lies in its band. -/
lemma inner_subset_range (e : T.InteriorEdge) :
    (T.edge e.1).inner ⊆ range (β.band e).toFun := by
  rw [← β.side_eq e, ← (β.band e).range_line]
  rintro _ ⟨s, rfl⟩
  exact mem_range_self _

/-- Bands on different edges are disjoint. -/
lemma disjoint {e e' : T.InteriorEdge} (h : e ≠ e') :
    Disjoint (range (β.band e).toFun) (range (β.band e').toFun) :=
  (T.edgeStar_disjoint (i := e.1) (j := e'.1) fun h' => h (Subtype.ext h')).mono
    (β.side_eq e ▸ (β.band e).range_subset_edgeStar)
    (β.side_eq e' ▸ (β.band e').range_subset_edgeStar)

end EdgeBands

end Canon.IdealTriangulation

end
