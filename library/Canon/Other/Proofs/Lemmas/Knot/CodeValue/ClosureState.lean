import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Contract
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Crossing
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Rename
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Mathlib.Data.List.Nodup

/-!
# The closed-up word cut along a line

The closure diagram of a word, cut along a line that crosses every position once, has one vertex
more: nested minima whose ends are the ends below and above the cut.
-/

namespace Canon.BraidWord

open SlicedTangle CodeValue

variable {n : ℕ} (w : BraidWord n)

/-- The slots of the crossings, and the two ends at the cut in each position: `false` for the end
below the letters, `true` for the one above them. -/
abbrev CutSlot : Type := (Fin w.length × Fin 4) ⊕ (Fin n × Bool)

/-- The letters at a position, from the top. -/
def touching (p : Fin n) : List (Fin w.length) :=
  (List.finRange w.length).filter fun c => w.Touches c p

theorem mem_touching {p : Fin n} {c : Fin w.length} : c ∈ w.touching p ↔ w.Touches c p := by
  simp [touching]

theorem nodup_touching (p : Fin n) : (w.touching p).Nodup := (List.nodup_finRange _).filter _

/-- The end at a slot of the cut diagram. -/
def cutEnd : w.CutSlot → CodeValue.End
  | .inl x => w.closureDiagram.slotEnd x
  | .inr (_, b) => ((), b)

/-- The slot of a crossing at a position, at the top when `out` is false. -/
def slotOn (p : Fin n) (out : Bool) (c : Fin w.length) : Fin w.length × Fin 4 :=
  (c, slotAt (w.get c).2 out (decide (p = BraidGroup.right (w.get c).1)))

@[simp]
theorem slotOn_fst (p : Fin n) (out : Bool) (c : Fin w.length) : (w.slotOn p out c).1 = c := rfl

theorem slotIsOut_slotOn (p : Fin n) (out : Bool) (c : Fin w.length) :
    w.slotIsOut (w.slotOn p out c) = out :=
  w.slotIsOut_mk c _ _

theorem slotPos_slotOn {p : Fin n} {c : Fin w.length} (h : w.Touches c p) (out : Bool) :
    w.slotPos (w.slotOn p out c) = p :=
  w.slotPos_mk h out

theorem slotOn_self (x : Fin w.length × Fin 4) :
    w.slotOn (w.slotPos x) (w.slotIsOut x) x.1 = x := by
  obtain ⟨c, s⟩ := x
  have hr : decide (w.slotPos (c, s) = BraidGroup.right (w.get c).1) =
      slotIsRight (w.get c).2 s := by
    unfold slotPos
    cases h : slotIsRight (w.get c).2 s <;> simp [left_ne_right]
  simp only [slotOn, hr]
  exact Prod.ext rfl (slotAt_slotIsRight _ _)

/-- The edges of the cut diagram: those of the closure, but the edges over the cut end at it. -/
def cutEdge : w.CutSlot → w.CutSlot
  | .inl x =>
    if w.slotIsOut x then
      if (w.touching (w.slotPos x)).getLast? = some x.1 then .inr (w.slotPos x, false)
      else .inl (w.closureEdge x)
    else
      if (w.touching (w.slotPos x)).head? = some x.1 then .inr (w.slotPos x, true)
      else .inl (w.closureEdge x)
  | .inr (p, false) => ((w.touching p).getLast?).elim (.inr (p, true)) (.inl ∘ w.slotOn p true)
  | .inr (p, true) => ((w.touching p).head?).elim (.inr (p, false)) (.inl ∘ w.slotOn p false)

/-- After the last letter at a position comes the first. -/
theorem nextCrossing_eq_head_iff {p : Fin n} {c : Fin w.length} :
    (w.touching p).head? = some (w.nextCrossing p c) ↔ (w.touching p).getLast? = some c := by
  show _ = some ((w.touching p).formPerm c) ↔ _
  cases h : w.touching p with
  | nil => simp
  | cons a l =>
    simp only [List.head?_cons, List.getLast?_cons, Option.some.injEq]
    nth_rw 1 [← List.formPerm_apply_getLast a l]
    rw [(List.formPerm (a :: l)).injective.eq_iff]
    simp [List.getLast_eq_getLastD]

theorem closureEdge_eq (x : Fin w.length × Fin 4) :
    w.closureEdge x = w.slotOn (w.slotPos x) (!w.slotIsOut x)
      (if w.slotIsOut x then w.nextCrossing (w.slotPos x) x.1
        else (w.nextCrossing (w.slotPos x)).symm x.1) := rfl

theorem cutEdge_cutEdge (x : w.CutSlot) : w.cutEdge (w.cutEdge x) = x := by
  rcases x with x | ⟨p, _ | _⟩
  · have hp := w.slotPos_closureEdge x
    have ho := w.slotIsOut_closureEdge x
    have key := w.closureEdge_closureEdge x
    have hself := w.slotOn_self x
    cases h : w.slotIsOut x
    · by_cases hh : (w.touching (w.slotPos x)).head? = some x.1
      · simp only [h] at hself
        simp [cutEdge, h, hh, hself]
      · have hl : (w.touching (w.slotPos x)).getLast? ≠ some (w.closureEdge x).1 := by
          rw [Ne, ← w.nextCrossing_eq_head_iff]
          simpa [closureEdge_eq, slotOn, h] using hh
        simp [cutEdge, h, hh, ho, hp, hl, key]
    · by_cases hh : (w.touching (w.slotPos x)).getLast? = some x.1
      · simp only [h] at hself
        simp [cutEdge, h, hh, hself]
      · have hl : (w.touching (w.slotPos x)).head? ≠ some (w.closureEdge x).1 := by
          rw [show (w.closureEdge x).1 = w.nextCrossing (w.slotPos x) x.1 by
            simp [closureEdge_eq, slotOn, h], Ne, w.nextCrossing_eq_head_iff]
          exact hh
        simp [cutEdge, h, hh, ho, hp, hl, key]
  · cases h : (w.touching p).getLast? with
    | none => simp [cutEdge, List.getLast?_eq_none_iff.1 h]
    | some c =>
      have hc := w.mem_touching.1 (List.mem_of_getLast? h)
      simp [cutEdge, h, slotIsOut_slotOn, w.slotPos_slotOn hc]
  · cases h : (w.touching p).head? with
    | none => simp [cutEdge, List.head?_eq_none_iff.1 h]
    | some c =>
      have hc := w.mem_touching.1 (List.mem_of_head? h)
      simp [cutEdge, h, slotIsOut_slotOn, w.slotPos_slotOn hc]

theorem cutEnd_cutEdge (x : w.CutSlot) : w.cutEnd (w.cutEdge x) = (w.cutEnd x).flip := by
  have hs : ∀ y : Fin w.length × Fin 4,
      w.closureDiagram.slotEnd y = ((), w.slotIsOut y) := fun _ => rfl
  rcases x with x | ⟨p, _ | _⟩
  · cases h : w.slotIsOut x <;> simp only [cutEdge, h, Bool.false_eq_true, if_false, if_true] <;>
      split <;> simp [cutEnd, hs, h, TangleEnd.flip, w.slotIsOut_closureEdge]
  · cases h : (w.touching p).getLast? <;>
      simp [cutEdge, h, cutEnd, hs, TangleEnd.flip, slotIsOut_slotOn]
  · cases h : (w.touching p).head? <;>
      simp [cutEdge, h, cutEnd, hs, TangleEnd.flip, slotIsOut_slotOn]

/-- The edges of the cut diagram, reversing the ends. -/
def cutEdges : Edges w.cutEnd where
  partner := Function.Involutive.toPerm _ w.cutEdge_cutEdge
  partner_partner := w.cutEdge_cutEdge
  partner_ne x h := by
    have := w.cutEnd_cutEdge x
    rw [show w.cutEdge x = x from h] at this
    simp [TangleEnd.flip, Prod.ext_iff] at this
  flip := w.cutEnd_cutEdge

/-- The ends below the cut from left to right, and those above it from right to left. -/
def cutVertex : Vertex w.cutEnd where
  slots := (List.finRange n).map (fun p => .inr (p, false)) ++
    (List.finRange n).reverse.map fun p => .inr (p, true)
  word := cupsWord (List.replicate n ((), false))
  isPath := by
    have h := isPath_cupsWord (Coupon := NoCoupon Unit) (List.replicate n ((((), false)) : CodeValue.End))
    simpa [cutEnd, Function.comp_def, List.map_const', dualEnds, TangleEnd.flip,
      List.reverse_replicate] using h

/-- The crossings of the cut diagram. -/
def cutCrossings : State w.cutEnd :=
  renameState (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl (fun _ => rfl)
    ↑((List.finRange w.length).map fun c =>
      (⟦w.closureDiagram.crossingVertex c⟧ : Quotient (rotSetoid w.closureDiagram.slotEnd)))

/-- The state of the cut diagram. -/
def cutState : State w.cutEnd := w.cutVertex.cls ::ₘ w.cutCrossings

theorem renameState_codeState :
    renameState (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl (fun _ => rfl)
        w.closureDiagram.codeState =
      w.cutCrossings + Multiset.replicate w.closureDiagram.numFreeCircles
        ((w.closureDiagram.circleVertex ()).rename (e := w.cutEnd) Sum.inl (fun _ => rfl)).cls := by
  simp [LinkDiagram.codeState_uncoloured, cutCrossings, renameState, ← Multiset.coe_add,
    renameClass, ← Multiset.coe_replicate]
  exact congrArg₂ (· + ·) (congrArg _ List.map_map.symm) rfl

end Canon.BraidWord
