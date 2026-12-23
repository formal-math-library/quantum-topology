import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Frames of alternating codes

In an alternating code every edge has one over end, so the edges are numbered by the pairs of a
crossing `c` and a bit `i`, the over end being the slot `2i + 1` of `c`. A frame records the under
end of each edge. The same pairs number the white corners, the one that leaves `c` by slot `2i`,
and the black corners, the one that leaves by slot `2i + 1`; so black faces are the orbits of
`under` and white faces those of `whiteNext`.
-/

namespace Canon.Flyping

/-- The number of classes of the equivalence relation that a relation generates. -/
noncomputable def classCount {α : Type*} (r : α → α → Prop) : ℕ :=
  Nat.card (Quotient (Relation.EqvGen.setoid r))

/-- An alternating code on the crossings `C`, free circles aside: the edge whose over end is the
slot `2i + 1` of `c` has as under end the slot `2i'` of `c'` for `(c', i') = under (c, i)`. -/
structure Frame (C : Type*) where
  /-- The under end of each edge. -/
  under : Equiv.Perm (C × Bool)

namespace Frame

variable {C : Type*} (F : Frame C)

/-- Exchanges the two edges, white corners or black corners at one crossing. -/
def flip : Equiv.Perm (C × Bool) := Equiv.prodCongr (Equiv.refl C)
    (Function.Involutive.toPerm not Bool.not_not)

@[simp] theorem flip_apply (k : C × Bool) : flip k = (k.1, !k.2) := rfl

theorem flip_flip (k : C × Bool) : flip (flip k) = k := by simp

/-- The white corner that follows a white corner round its face. -/
def whiteNext : Equiv.Perm (C × Bool) := F.under.symm.trans flip

/-- The number of black faces. -/
noncomputable def numBlack : ℕ := classCount fun k l => F.under k = l

/-- The number of white faces. -/
noncomputable def numWhite : ℕ := classCount fun k l => F.whiteNext k = l

/-- A frame is spherical when it is connected and satisfies Euler's formula. -/
def IsSpherical [Fintype C] : Prop :=
  classCount (fun k l => F.under k = l ∨ flip k = l) = 1 ∧
    F.numBlack + F.numWhite = Fintype.card C + 2

/-- A frame is reduced when no face meets itself at a crossing. -/
def IsReduced : Prop :=
  ∀ k, ¬ Relation.EqvGen (fun a b => F.under a = b) k (flip k) ∧
    ¬ Relation.EqvGen (fun a b => F.whiteNext a = b) k (flip k)

/-- The frame of the mirrored code: crossings are switched, so the colours are exchanged. -/
def mirror : Frame C where
  under := flip.trans F.under.symm

@[simp] theorem mirror_whiteNext : F.mirror.whiteNext = F.under := by
  refine Equiv.ext fun k => ?_
  simp [mirror, whiteNext]

/-- The slot at the over end of an edge of a frame. -/
def overSlot (k : C × Bool) : C × Fin 4 := (k.1, if k.2 then 3 else 1)

/-- The slot at the under end of the edge with that number. -/
def underSlot (k : C × Bool) : C × Fin 4 := (k.1, if k.2 then 2 else 0)

end Frame

section OfDiagram

variable {D : UnorientedDiagram} (h : D.IsAlternating)

include h in
/-- In an alternating code an edge from an over slot ends at an under slot. -/
theorem edge_overSlot (k : Fin D.numCrossings × Bool) :
    ∃ l, D.edge (Frame.overSlot k) = Frame.underSlot l := by
  have key : ∀ (b : Bool) (t : Fin 4), ((if b then 3 else 1 : Fin 4) : ℕ) % 2 ≠ (t : ℕ) % 2 →
      t = if decide (t = 2) then 2 else 0 := by decide
  exact ⟨((D.edge (Frame.overSlot k)).1, decide ((D.edge (Frame.overSlot k)).2 = 2)),
    Prod.ext rfl (key k.2 _ (h (Frame.overSlot k)))⟩

/-- The frame of an alternating code. -/
noncomputable def Frame.ofDiagram : Frame (Fin D.numCrossings) where
  under := Equiv.ofBijective (fun k => (edge_overSlot h k).choose)
    (Finite.injective_iff_bijective.1 fun k l hkl => by
      have hk := (edge_overSlot h k).choose_spec
      have hl := (edge_overSlot h l).choose_spec
      rw [hkl, ← hl] at hk
      have := D.edge.injective hk
      obtain ⟨c, b⟩ := k
      obtain ⟨c', b'⟩ := l
      revert this
      cases b <;> cases b' <;> simp [Frame.overSlot])

theorem Frame.edge_ofDiagram (k : Fin D.numCrossings × Bool) :
    D.edge (Frame.overSlot k) = Frame.underSlot ((Frame.ofDiagram h).under k) :=
  (edge_overSlot h k).choose_spec

end OfDiagram

end Canon.Flyping
