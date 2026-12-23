import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Traversal

/-!
# The state of an oriented diagram code

A crossing is visited by two strands. The visit `(c, false)` is that of the strand which runs
east when the other runs north: the upper strand at a positive crossing and the lower one at a
negative crossing. The edges give the successor of each visit.
-/

namespace Canon

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The slot at which a visit enters its crossing. -/
def visitIn (w : Fin D.numCrossings × Bool) : Fin D.numCrossings × Fin 4 :=
  (w.1, D.inSlot w.1 (xor w.2 (D.isPositive w.1)))

/-- The slot at which a visit leaves its crossing. -/
def visitOut (w : Fin D.numCrossings × Bool) : Fin D.numCrossings × Fin 4 :=
  (w.1, D.outSlot w.1 (xor w.2 (D.isPositive w.1)))

/-- The visit through a slot. -/
def slotVisit (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Bool :=
  (x.1, xor (decide ((x.2 : ℕ) % 2 = 1)) (D.isPositive x.1))

/-- A visit leaves its crossing opposite to where it enters. -/
lemma visitOut_eq_opposite (w : Fin D.numCrossings × Bool) :
    D.visitOut w = D.opposite (D.visitIn w) := by
  obtain ⟨c, b⟩ := w
  cases b <;> cases h : D.isPositive c <;>
    simp [visitIn, visitOut, inSlot, outSlot, UnorientedDiagram.opposite, h]

/-- The slot at which a visit enters is not outgoing. -/
lemma isOutgoing_visitIn (w : Fin D.numCrossings × Bool) :
    D.isOutgoing (D.visitIn w) = false := by
  obtain ⟨c, b⟩ := w
  cases b <;> cases h : D.isPositive c <;> simp [visitIn, inSlot, isOutgoing, h]

/-- The slot at which a visit leaves is outgoing. -/
lemma isOutgoing_visitOut (w : Fin D.numCrossings × Bool) :
    D.isOutgoing (D.visitOut w) = true := by
  obtain ⟨c, b⟩ := w
  cases b <;> cases h : D.isPositive c <;> simp [visitOut, outSlot, isOutgoing, h]

/-- The visit through the slot at which `w` enters is `w`. -/
@[simp] lemma slotVisit_visitIn (w : Fin D.numCrossings × Bool) :
    D.slotVisit (D.visitIn w) = w := by
  obtain ⟨c, b⟩ := w
  cases b <;> cases h : D.isPositive c <;> simp [visitIn, inSlot, slotVisit, h]

/-- The visit through the slot at which `w` leaves is `w`. -/
@[simp] lemma slotVisit_visitOut (w : Fin D.numCrossings × Bool) :
    D.slotVisit (D.visitOut w) = w := by
  obtain ⟨c, b⟩ := w
  cases b <;> cases h : D.isPositive c <;> simp [visitOut, outSlot, slotVisit, h]

/-- An incoming slot is the one at which its visit enters. -/
lemma visitIn_slotVisit {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = false) :
    D.visitIn (D.slotVisit x) = x := by
  obtain ⟨c, s⟩ := x
  revert hx
  fin_cases s <;> cases h : D.isPositive c <;> simp [visitIn, slotVisit, inSlot, isOutgoing, h]

/-- An outgoing slot is the one at which its visit leaves. -/
lemma visitOut_slotVisit {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) :
    D.visitOut (D.slotVisit x) = x := by
  obtain ⟨c, s⟩ := x
  revert hx
  fin_cases s <;> cases h : D.isPositive c <;> simp [visitOut, slotVisit, outSlot, isOutgoing, h]

/-- Opposite slots belong to the same visit. -/
@[simp] lemma slotVisit_opposite (x : Fin D.numCrossings × Fin 4) :
    D.slotVisit (D.opposite x) = D.slotVisit x := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [slotVisit, UnorientedDiagram.opposite]

/-- The visit that follows a visit along its component. -/
def visitPerm : Equiv.Perm (Fin D.numCrossings × Bool) where
  toFun w := D.slotVisit (D.edge (D.visitOut w))
  invFun w := D.slotVisit (D.edge (D.visitIn w))
  left_inv w := by
    dsimp only
    rw [D.visitIn_slotVisit (by rw [isOutgoing_edge, isOutgoing_visitOut]; rfl),
      D.edge_edge, slotVisit_visitOut]
  right_inv w := by
    dsimp only
    rw [D.visitOut_slotVisit (by rw [isOutgoing_edge, isOutgoing_visitIn]; rfl),
      D.edge_edge, slotVisit_visitIn]

/-- The next visit enters at the other end of the edge by which the previous one leaves. -/
lemma visitIn_visitPerm (w : Fin D.numCrossings × Bool) :
    D.visitIn (D.visitPerm w) = D.edge (D.visitOut w) :=
  D.visitIn_slotVisit (by rw [isOutgoing_edge, isOutgoing_visitOut]; rfl)

/-- The edge at an outgoing slot leads to the next visit. -/
lemma visitPerm_slotVisit {x : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) :
    D.visitPerm (D.slotVisit x) = D.slotVisit (D.edge x) := by
  show D.slotVisit (D.edge (D.visitOut (D.slotVisit x))) = _
  rw [D.visitOut_slotVisit hx]

/-- The upper visit at each crossing. -/
def upperVisit (c : Fin D.numCrossings) : Bool := !D.isPositive c

/-- The components with crossings are the cycles of the successor. -/
theorem numComponents_eq_numCycles :
    D.numComponents = SkeinState.numCycles D.visitPerm + D.numFreeCircles := by
  classical
  unfold UnorientedDiagram.numComponents SkeinState.numCycles
  rw [numClassesUnder_eq_card_quotient D.edge.injective
    (Function.Involutive.injective fun x => by
      obtain ⟨c, s⟩ := x
      fin_cases s <;> simp [UnorientedDiagram.opposite])]
  congr 1
  refine Nat.card_congr
    { toFun := Quotient.map' D.slotVisit fun x y h => ?_
      invFun := Quotient.map' D.visitIn fun w w' h => ?_
      left_inv := fun q => Quotient.inductionOn' q fun x => Quotient.sound' ?_
      right_inv := fun q => Quotient.inductionOn' q fun w => by simp [Quotient.map'_mk''] }
  · change D.visitPerm.SameCycle _ _
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · cases ha : D.isOutgoing a
        · rw [← D.edge_edge a, ← D.visitPerm_slotVisit
            (show D.isOutgoing (D.edge a) = true by rw [isOutgoing_edge, ha]; rfl), D.edge_edge]
          exact Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)
        · rw [← D.visitPerm_slotVisit ha]
          exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      · rw [slotVisit_opposite]
    | refl a => exact .refl _ _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · obtain ⟨k, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      refine .trans _ _ _ (ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))) ?_
      rw [pow_succ', Equiv.Perm.mul_apply, visitIn_visitPerm, visitOut_eq_opposite]
      exact .trans _ _ _ (.rel _ _ (Or.inr rfl)) (.rel _ _ (Or.inl rfl))
  · cases hx : D.isOutgoing x
    · rw [D.visitIn_slotVisit hx]
    · refine .rel _ _ (Or.inr ?_)
      rw [← visitOut_eq_opposite, D.visitOut_slotVisit hx]

end LinkDiagram

end Canon
