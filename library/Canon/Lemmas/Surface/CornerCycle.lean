/-
The corners around a boundary vertex of an ideal triangulation do not form a cycle.
-/
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Logic.Relation

/-!
# Corners around a boundary vertex

The corners of the faces of an ideal triangulation around an ideal vertex are ordered by
`Surface.CornerGlued`: each corner has at most one neighbour on each side, because an edge is a
side at most twice.  Around a puncture in the interior the corners form a cycle; around an end of
a boundary edge they form a chain that stops at the boundary, so no corner is joined to itself
by a chain of glued corners.

The file also holds the labelling `Surface.loopSide` of the sides of the two faces along a loop
around a puncture, with its chains of corners: the smallest labelling in which the two ends of a
side are joined by a chain of glued corners.
-/

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- A corner is glued to at most one corner on its first side. -/
theorem cornerGlued_left_unique {a b b' : F × Fin 3} (h : CornerGlued T.side a b)
    (h' : CornerGlued T.side a b') : b = b' := by
  rcases T.side_le_two (b.1, b.2 + 2) a (b'.1, b'.2 + 2) h.2.symm h'.2 with h1 | h1 | h1
  · exact absurd h1.symm h.1
  · exact absurd h1 h'.1
  · exact Prod.ext (Prod.mk.inj h1).1 (add_right_cancel (Prod.mk.inj h1).2)

/-- A corner is glued to at most one corner on its second side. -/
theorem cornerGlued_right_unique {a b b' : F × Fin 3} (h : CornerGlued T.side b a)
    (h' : CornerGlued T.side b' a) : b = b' := by
  rcases T.side_le_two b (a.1, a.2 + 2) b' h.2 h'.2.symm with h1 | h1 | h1
  · exact absurd h1 h.1
  · exact absurd h1.symm h'.1
  · exact h1

/-- If a chain of glued corners leads from a corner back to itself, then it leads back from
every corner that it reaches. -/
theorem transGen_cornerGlued_symm {p b : F × Fin 3}
    (hc : Relation.TransGen (fun x y => CornerGlued T.side y x) p p)
    (hb : Relation.TransGen (fun x y => CornerGlued T.side y x) p b) :
    Relation.TransGen (fun x y => CornerGlued T.side y x) b p := by
  have key : ∀ {x y : F × Fin 3}, Relation.TransGen (fun x y => CornerGlued T.side y x) x p →
      CornerGlued T.side y x → Relation.TransGen (fun x y => CornerGlued T.side y x) y p := by
    intro x y hx hxy
    obtain ⟨c, hxc, hcp⟩ := Relation.TransGen.head'_iff.1 hx
    obtain rfl : y = c := T.cornerGlued_right_unique hxy hxc
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hcp with h | h
    · rw [← h]
      exact hc
    · exact h
  induction hb with
  | single h => exact key hc h
  | tail _ h2 ih => exact key ih h2

/-- Around an end of a boundary edge the corners do not form a cycle: no corner at a boundary
vertex is joined to itself by a chain of glued corners. -/
theorem not_transGen_cornerGlued_self {p : F × Fin 3}
    (hp : T.IsBoundaryVertex (T.vertex p.1 p.2)) :
    ¬ Relation.TransGen (fun x y => CornerGlued T.side y x) p p := by
  intro hc
  have hmem : ∀ x y : F × Fin 3, Relation.EqvGen (CornerGlued T.side) x y →
      (Relation.TransGen (fun x y => CornerGlued T.side y x) p x ↔
        Relation.TransGen (fun x y => CornerGlued T.side y x) p y) := by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      refine ⟨fun hx => ?_, fun hy => hy.tail h⟩
      obtain ⟨b, hpb, hbx⟩ := Relation.TransGen.tail'_iff.1 hx
      obtain rfl : y = b := T.cornerGlued_left_unique h hbx
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hpb with h' | h'
      · rw [h']
        exact hc
      · exact h'
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨g, m, ⟨q, -, hq⟩, hv | hv⟩ := hp
  · have h1 : Relation.TransGen (fun x y => CornerGlued T.side y x) p (g, m) :=
      (hmem p (g, m) (Quot.eqvGen_exact hv.symm)).1 hc
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.1 h1
    exact hb.1 ((hq (g, m) rfl).trans (hq (b.1, b.2 + 2) hb.2.symm).symm)
  · have h1 : Relation.TransGen (fun x y => CornerGlued T.side y x) p (g, m + 1) :=
      (hmem p (g, m + 1) (Quot.eqvGen_exact hv.symm)).1 hc
    obtain ⟨c, hc1, -⟩ := Relation.TransGen.head'_iff.1 (T.transGen_cornerGlued_symm hc h1)
    have e : m + 1 + 2 = m := by
      rw [add_assoc]
      exact add_zero m
    have hc2 : T.side c.1 c.2 = T.side g m := by
      have := hc1.2
      rwa [e] at this
    have hc3 : (c.1, c.2) ≠ (g, m) := by
      have := hc1.1
      rwa [e] at this
    exact hc3 ((hq c hc2).trans (hq (g, m) rfl).symm)

end Surface.IdealTriangulation

namespace Surface

/-- No chain of steps of a relation leaves a set that no step leaves. -/
theorem not_transGen_of_forall {α : Type*} {r : α → α → Prop} (P : α → Prop) {a b : α}
    (hP : ∀ x y, P x → r x y → P y) (ha : P a) (hb : ¬ P b) : ¬ Relation.TransGen r a b := by
  have key : ∀ c, Relation.TransGen r a c → P c := by
    intro c h
    induction h with
    | single h => exact hP _ _ ha h
    | tail _ h ih => exact hP _ _ ih h
  exact fun h => hb (key b h)

/-- The sides of a loop around a puncture, seen from both of its faces.  The face `1` is a
folded triangle, inside the loop: its side `0` is the loop `0`, and its sides `1` and `2` are
glued to each other along the edge `3`, which joins the vertex of the loop to the puncture.  The
face `0` lies outside the loop: its side `0` is the loop, and its sides `1` and `2` are the
edges `1` and `2`, which are not glued. -/
def loopSide : Fin 2 → Fin 3 → Fin 4 :=
  ![![0, 1, 2], ![0, 3, 3]]

/-- The corners around the vertex of the loop, in their order: the end of the loop in the outer
face, the two corners of the folded triangle, the start of the loop in the outer face. -/
theorem cornerGlued_loopSide :
    CornerGlued loopSide (1, 0) (0, 1) ∧ CornerGlued loopSide (1, 1) (1, 0) ∧
      CornerGlued loopSide (0, 0) (1, 1) := by
  simp only [CornerGlued, loopSide]
  decide

/-- Inside the loop, the start of the loop in the folded triangle is clockwise to its end: a
chain of glued corners leads from the start to the end, and none leads back. -/
theorem transGen_loopSide_inner :
    Relation.TransGen (fun p q => CornerGlued loopSide q p) (1, 0) (1, 0 + 1) ∧
      ¬ Relation.TransGen (fun p q => CornerGlued loopSide q p) (1, 0 + 1) (1, 0) := by
  refine ⟨Relation.TransGen.single cornerGlued_loopSide.2.1, ?_⟩
  refine not_transGen_of_forall (fun x => x = (1, 1) ∨ x = (0, 0)) ?_ (Or.inl rfl) (by decide)
  simp only [CornerGlued, loopSide]
  decide

/-- Outside the loop, the end of the loop in the outer face is clockwise to its start: a chain
of glued corners leads from the end to the start, through the folded triangle, and none leads
back. -/
theorem transGen_loopSide_outer :
    Relation.TransGen (fun p q => CornerGlued loopSide q p) (0, 0 + 1) (0, 0) ∧
      ¬ Relation.TransGen (fun p q => CornerGlued loopSide q p) (0, 0) (0, 0 + 1) := by
  have h1 : Relation.TransGen (fun p q => CornerGlued loopSide q p) (0, 0 + 1) (1, 0) :=
    Relation.TransGen.single cornerGlued_loopSide.1
  refine ⟨(h1.tail cornerGlued_loopSide.2.1).tail cornerGlued_loopSide.2.2, ?_⟩
  refine not_transGen_of_forall (fun x => x = (0, 0)) ?_ rfl (by decide)
  simp only [CornerGlued, loopSide]
  decide

/-- The folded edge joins the vertex of the loop to the puncture: no chain of glued corners
joins its two ends, in either direction. -/
theorem not_transGen_loopSide_folded :
    ¬ Relation.TransGen (fun p q => CornerGlued loopSide q p) (1, 1) (1, 1 + 1) ∧
      ¬ Relation.TransGen (fun p q => CornerGlued loopSide q p) (1, 1 + 1) (1, 1) := by
  constructor
  · refine not_transGen_of_forall (fun x => x = (1, 1) ∨ x = (0, 0)) ?_ (Or.inl rfl) (by decide)
    simp only [CornerGlued, loopSide]
    decide
  · refine not_transGen_of_forall (fun x => x = (1, 2)) ?_ rfl (by decide)
    simp only [CornerGlued, loopSide]
    decide

end Surface
