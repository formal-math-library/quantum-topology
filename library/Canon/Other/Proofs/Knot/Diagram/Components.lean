import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Components of a link diagram

The components of a diagram as a finite type, the visits of an oriented diagram to its crossings
in the order of travel, and the writhe of one component with itself.
-/

namespace Canon

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The slots on the component through a given slot. -/
def componentSlots (x : Fin D.numCrossings × Fin 4) : Finset (Fin D.numCrossings × Fin 4) :=
  closureUnder D.edge D.opposite x

/-- The components of the link that a diagram draws: the sets of slots that lie on one component,
and the free circles.
-/
abbrev Component : Type :=
  {S // S ∈ Finset.univ.image D.componentSlots} ⊕ Fin D.numFreeCircles

/-- The component through a slot. -/
def componentOf (x : Fin D.numCrossings × Fin 4) : D.Component :=
  Sum.inl ⟨D.componentSlots x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

theorem componentOf_eq_iff {x y : Fin D.numCrossings × Fin 4} :
    D.componentOf x = D.componentOf y ↔ generatedSetoid D.edge D.opposite x y := by
  have key : ∀ a b, b ∈ D.componentSlots a ↔ generatedSetoid D.edge D.opposite a b := fun a b =>
    mem_closureUnder_iff D.edge_injective D.opposite_involutive.injective
  simp only [componentOf, Sum.inl.injEq, Subtype.mk.injEq]
  refine ⟨fun h => ?_, fun h => Finset.ext fun z => ?_⟩
  · exact (key x y).1 (h ▸ (key y y).2 (Relation.EqvGen.refl y))
  · simp only [key]
    exact ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hz,
      fun hz => Relation.EqvGen.trans _ _ _ h hz⟩

theorem componentOf_edge (x : Fin D.numCrossings × Fin 4) :
    D.componentOf (D.edge x) = D.componentOf x :=
  (D.componentOf_eq_iff.2 (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm

theorem componentOf_opposite (x : Fin D.numCrossings × Fin 4) :
    D.componentOf (D.opposite x) = D.componentOf x :=
  (D.componentOf_eq_iff.2 (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The component of one of the two strands at a crossing; `true` is the upper strand. -/
def componentAt (v : Fin D.numCrossings × Bool) : D.Component :=
  D.componentOf (v.1, D.inSlot v.1 v.2)

theorem inSlot_visitOfSlot {x : Fin D.numCrossings × Fin 4} (h : D.isOutgoing x = false) :
    ((D.visitOfSlot x).1, D.inSlot (D.visitOfSlot x).1 (D.visitOfSlot x).2) = x := by
  conv_rhs => rw [D.eq_slot_of_isOutgoing x, h]
  rfl

theorem outSlot_visitOfSlot {x : Fin D.numCrossings × Fin 4} (h : D.isOutgoing x = true) :
    ((D.visitOfSlot x).1, D.outSlot (D.visitOfSlot x).1 (D.visitOfSlot x).2) = x := by
  conv_rhs => rw [D.eq_slot_of_isOutgoing x, h]
  rfl

/-- Travelling along the link: from a visit of a crossing to the next visit, as in the Gauss
diagram. -/
def nextVisit : Equiv.Perm (Fin D.numCrossings × Bool) := D.gaussDiagram.next

/-- Travelling along the link does not leave the component. -/
theorem componentAt_nextVisit (v : Fin D.numCrossings × Bool) :
    D.componentAt (D.nextVisit v) = D.componentAt v := by
  have h : D.opposite (v.1, D.inSlot v.1 v.2) = (v.1, D.outSlot v.1 v.2) := by
    obtain ⟨c, b⟩ := v
    cases b <;> cases hp : D.isPositive c <;> simp [UnorientedDiagram.opposite, inSlot, outSlot, hp]
  rw [componentAt, componentAt, ← D.componentOf_opposite (v.1, _), h,
    ← D.componentOf_edge (v.1, D.outSlot v.1 v.2)]
  exact congrArg _ (D.inSlot_visitOfSlot (by rw [isOutgoing_edge, isOutgoing_outSlot]; rfl))

/-- The writhe of one component with itself: the sum of the signs of the crossings at which both
strands lie on it. It is the blackboard framing of that component.
-/
def selfWrithe (i : D.Component) : ℤ :=
  ∑ c ∈ Finset.univ.filter (fun c => D.componentAt (c, false) = i ∧ D.componentAt (c, true) = i),
    D.sign c

end LinkDiagram

end Canon
