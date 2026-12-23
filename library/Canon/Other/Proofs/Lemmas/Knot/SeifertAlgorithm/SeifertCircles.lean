import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The successor along the Seifert circles of a diagram code

A strand leaving a crossing runs along its edge to the next crossing and in the oriented smoothing
leaves that crossing by the other strand. The Seifert circles with crossings are the cycles of
this successor.
-/

noncomputable section

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

lemma outSlot_decide_ne_two {c : Fin D.numCrossings} {s : Fin 4}
    (h : D.isOutgoing (c, s) = true) : D.outSlot c (decide (s ≠ 2)) = s := by
  cases hc : D.isPositive c <;> fin_cases s <;> simp_all [isOutgoing, outSlot]

lemma inSlot_decide_ne_zero {c : Fin D.numCrossings} {s : Fin 4}
    (h : D.isOutgoing (c, s) = false) : D.inSlot c (decide (s ≠ 0)) = s := by
  cases hc : D.isPositive c <;> fin_cases s <;> simp_all [isOutgoing, inSlot]

lemma decide_inSlot_eq_zero (c : Fin D.numCrossings) (b : Bool) :
    decide (D.inSlot c b = 0) = !b := by
  cases b <;> cases h : D.isPositive c <;> simp [inSlot, h]

lemma decide_outSlot_ne_two (c : Fin D.numCrossings) (b : Bool) :
    decide (D.outSlot c b ≠ 2) = b := by
  cases b <;> cases h : D.isPositive c <;> simp [outSlot, h]

/-- The next strand along a Seifert circle, `true` being the upper strand at a crossing: along
the edge, then out of the next crossing by the other strand. -/
def seifertNext : Equiv.Perm (Fin D.numCrossings × Bool) where
  toFun v := ((D.edge (v.1, D.outSlot v.1 v.2)).1,
    decide ((D.edge (v.1, D.outSlot v.1 v.2)).2 = 0))
  invFun v := ((D.edge (v.1, D.inSlot v.1 (!v.2))).1,
    decide ((D.edge (v.1, D.inSlot v.1 (!v.2))).2 ≠ 2))
  left_inv v := by
    obtain ⟨c, b⟩ := v
    dsimp only
    have h := D.isOutgoing_edge (c, D.outSlot c b)
    rw [D.isOutgoing_outSlot] at h
    generalize hy : D.edge (c, D.outSlot c b) = y at h ⊢
    obtain ⟨c', s⟩ := y
    rw [show (!decide (s = 0)) = decide (s ≠ 0) by simp, D.inSlot_decide_ne_zero h, ← hy,
      D.edge_edge, D.decide_outSlot_ne_two]
  right_inv v := by
    obtain ⟨c, b⟩ := v
    dsimp only
    have h := D.isOutgoing_edge (c, D.inSlot c (!b))
    rw [D.isOutgoing_inSlot] at h
    generalize hy : D.edge (c, D.inSlot c (!b)) = y at h ⊢
    obtain ⟨c', s⟩ := y
    rw [D.outSlot_decide_ne_two h, ← hy, D.edge_edge, D.decide_inSlot_eq_zero, Bool.not_not]

/-- An edge into the lower or upper strand of a crossing is followed by the other strand. -/
lemma seifertNext_eq {c c' : Fin D.numCrossings} {b b' : Bool}
    (h : D.edge (c, D.outSlot c b) = (c', D.inSlot c' b')) :
    D.seifertNext (c, b) = (c', !b') := by
  simp [seifertNext, h, D.decide_inSlot_eq_zero]

/-- The Seifert circles that pass crossings. -/
abbrev SeifertCycle : Type := Quotient (Equiv.Perm.SameCycle.setoid D.seifertNext)

end Canon.LinkDiagram
