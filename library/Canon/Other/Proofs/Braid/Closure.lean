import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Knot.Diagram.Projection
import Mathlib.GroupTheory.Perm.List

/-!
# The closure of a braid

A braid word read from top to bottom is a vertical stack of crossings. Joining, for every
position, the top end to the bottom end by an arc that runs round an axis makes a link diagram in
which all strands of the braid run downwards. The closure of a braid is a relation on links: a
link is a closure when it is represented by this diagram for some word that spells the braid.
-/

namespace Canon

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- The letter at a crossing moves the strand in this position. -/
def Touches (c : Fin w.length) (p : Fin n) : Prop :=
  p = BraidGroup.left (w.get c).1 ∨ p = BraidGroup.right (w.get c).1

instance (c : Fin w.length) (p : Fin n) : Decidable (w.Touches c p) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Along the strand in a given position of the closed-up word, the crossing that follows a
crossing: the next one below it, or the highest one after the lowest. -/
def nextCrossing (p : Fin n) : Equiv.Perm (Fin w.length) :=
  ((List.finRange w.length).filter fun c => w.Touches c p).formPerm

/-- Whether a slot is on the right of a crossing between downward strands, by the sign of the
crossing. -/
def slotIsRight (positive : Bool) (s : Fin 4) : Bool :=
  if positive then ![false, false, true, true] s else ![true, false, false, true] s

/-- The slot at a crossing between downward strands that is at the bottom (`out`) or at the top,
and on the right or on the left. -/
def slotAt (positive out right : Bool) : Fin 4 :=
  if positive then (if out then (if right then 2 else 1) else if right then 3 else 0)
  else (if out then (if right then 3 else 2) else if right then 0 else 1)

/-- The position in which a slot lies. -/
def slotPos (x : Fin w.length × Fin 4) : Fin n :=
  if slotIsRight (w.get x.1).2 x.2 then BraidGroup.right (w.get x.1).1
  else BraidGroup.left (w.get x.1).1

/-- Whether a slot is at the bottom of its crossing, so that a downward strand leaves by it. -/
def slotIsOut (x : Fin w.length × Fin 4) : Bool :=
  ![false, (w.get x.1).2, true, !(w.get x.1).2] x.2

/-- The other end of the edge at a slot: at the same position, on the crossing that follows (for
a bottom slot) or precedes (for a top slot) along the closed-up word, on the opposite face. -/
def closureEdge (x : Fin w.length × Fin 4) : Fin w.length × Fin 4 :=
  let c := if w.slotIsOut x then w.nextCrossing (w.slotPos x) x.1
    else (w.nextCrossing (w.slotPos x)).symm x.1
  (c, slotAt (w.get c).2 (!w.slotIsOut x)
    (decide (w.slotPos x = BraidGroup.right (w.get c).1)))

theorem left_ne_right (i : Fin (n - 1)) : BraidGroup.left i ≠ BraidGroup.right i := by
  simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]

theorem touches_slotPos (x : Fin w.length × Fin 4) : w.Touches x.1 (w.slotPos x) := by
  unfold Touches slotPos
  split <;> simp

theorem touches_nextCrossing {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.Touches (w.nextCrossing p c) p := by
  have hc : c ∈ (List.finRange w.length).filter fun c => w.Touches c p := by simp [h]
  exact of_decide_eq_true (List.mem_filter.1 (List.formPerm_apply_mem_of_mem hc)).2

theorem touches_nextCrossing_symm {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.Touches ((w.nextCrossing p).symm c) p := by
  have hc : w.nextCrossing p ((w.nextCrossing p).symm c) ∈
      (List.finRange w.length).filter fun c => w.Touches c p := by simp [h]
  exact of_decide_eq_true (List.mem_filter.1 (List.mem_of_formPerm_apply_mem hc)).2

theorem slotIsRight_slotAt (b o r : Bool) : slotIsRight b (slotAt b o r) = r := by
  revert b o r; decide

theorem slotAt_slotIsRight (b : Bool) (s : Fin 4) :
    slotAt b (![false, b, true, !b] s) (slotIsRight b s) = s := by
  revert b s; decide

theorem slotPos_mk {c : Fin w.length} {p : Fin n} (h : w.Touches c p) (o : Bool) :
    w.slotPos (c, slotAt (w.get c).2 o (decide (p = BraidGroup.right (w.get c).1))) = p := by
  unfold slotPos
  rw [slotIsRight_slotAt]
  rcases h with h | h <;> subst h <;> simp [left_ne_right]

theorem slotIsOut_mk (c : Fin w.length) (o r : Bool) :
    w.slotIsOut (c, slotAt (w.get c).2 o r) = o := by
  unfold slotIsOut
  dsimp only
  generalize (w.get c).2 = b
  revert b o r; decide

theorem slotIsOut_closureEdge (x : Fin w.length × Fin 4) :
    w.slotIsOut (w.closureEdge x) = !w.slotIsOut x :=
  slotIsOut_mk _ _ _ _

theorem slotPos_closureEdge (x : Fin w.length × Fin 4) :
    w.slotPos (w.closureEdge x) = w.slotPos x := by
  refine slotPos_mk _ ?_ _
  split
  exacts [w.touches_nextCrossing (w.touches_slotPos x),
    w.touches_nextCrossing_symm (w.touches_slotPos x)]

theorem closureEdge_closureEdge (x : Fin w.length × Fin 4) :
    w.closureEdge (w.closureEdge x) = x := by
  have key : ∀ y, w.slotIsOut y = !w.slotIsOut x → w.slotPos y = w.slotPos x →
      (if w.slotIsOut y then w.nextCrossing (w.slotPos y) y.1
        else (w.nextCrossing (w.slotPos y)).symm y.1) = x.1 →
      w.closureEdge y = x := by
    intro y ho hp hc
    obtain ⟨c, s⟩ := x
    dsimp only at hc
    have hr : decide (w.slotPos (c, s) = BraidGroup.right (w.get c).1) =
        slotIsRight (w.get c).2 s := by
      unfold slotPos
      cases h : slotIsRight (w.get c).2 s <;> simp [left_ne_right]
    unfold closureEdge
    rw [hc, ho, hp, Bool.not_not]
    dsimp only
    rw [hr]
    exact Prod.ext rfl (slotAt_slotIsRight _ _)
  refine key _ (w.slotIsOut_closureEdge x) (w.slotPos_closureEdge x) ?_
  rw [slotIsOut_closureEdge, slotPos_closureEdge]
  cases h : w.slotIsOut x <;> simp [closureEdge, h]

/-- The diagram obtained by closing up a braid word: each letter is a crossing, the letters are
stacked from top to bottom in the order of the word, and in every position the lowest end is
joined to the highest one round an axis, without new crossings. All strands of the braid are
oriented downwards; a position that no letter moves gives a free circle.


-/
def closureDiagram : LinkDiagram where
  numCrossings := w.length
  numFreeCircles := (Finset.univ.filter fun p => ∀ c, ¬ w.Touches c p).card
  edge := Function.Involutive.toPerm _ w.closureEdge_closureEdge
  edge_edge := w.closureEdge_closureEdge
  edge_ne x h := by
    have := w.slotIsOut_closureEdge x
    rw [show w.closureEdge x = x from h] at this
    cases h' : w.slotIsOut x <;> simp [h'] at this
  isPositive c := (w.get c).2
  edge_outgoing := w.slotIsOut_closureEdge

end BraidWord

namespace BraidGroup

/-- The link `L` is a closure of the braid `β`: some word for `β` has a closed-up diagram which
represents `L`. Links are oriented, every strand of the braid running the same way, and are
taken up to ambient isotopy.


-/
def IsClosure {n : ℕ} (β : BraidGroup n) (L : Link) : Prop :=
  ∃ w : BraidWord n, ofWord w = β ∧ w.closureDiagram.Represents L

end BraidGroup

end Canon
