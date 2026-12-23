import Canon.Other.Proofs.Knot.Diagram.Components
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles

/-!
# The visits on a component of a link diagram

The visits on one component follow one another in the order of travel, and the components on
which no visit lies are the free circles.
-/

namespace Canon.LinkDiagram

variable (D : LinkDiagram)

theorem componentAt_visitOfSlot (x : Fin D.numCrossings × Fin 4) :
    D.componentAt (D.visitOfSlot x) = D.componentOf x := by
  cases h : D.isOutgoing x
  · exact congrArg D.componentOf (D.inSlot_visitOfSlot h)
  · have h' : D.isOutgoing (D.opposite x) = false := by rw [D.isOutgoing_opposite, h]; rfl
    have := congrArg D.componentOf (D.inSlot_visitOfSlot h')
    rwa [visitOfSlot_opposite, D.componentOf_opposite] at this

theorem componentAt_iterate_nextVisit (n : ℕ) (v : Fin D.numCrossings × Bool) :
    D.componentAt (D.nextVisit^[n] v) = D.componentAt v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', componentAt_nextVisit, ih]

/-- Two visits on one component follow one another in the order of travel. -/
theorem exists_iterate_nextVisit {v w : Fin D.numCrossings × Bool}
    (h : D.componentAt v = D.componentAt w) : ∃ n, D.nextVisit^[n] v = w := by
  have hc := D.circleSetoid_visitOfSlot (D.componentOf_eq_iff.1 h)
  rw [visitOfSlot_inSlot, visitOfSlot_inSlot] at hc
  exact GaussDiagram.circleSetoid_iff.1 hc

/-- A component that is no free circle carries a visit. -/
theorem exists_componentAt_eq (x : {S // S ∈ Finset.univ.image D.componentSlots}) :
    ∃ v, D.componentAt v = Sum.inl x := by
  obtain ⟨S, hS⟩ := x
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hS
  exact ⟨_, D.componentAt_visitOfSlot y⟩

/-- The components on which no visit lies are the free circles. -/
theorem forall_componentAt_ne_iff {i : D.Component} :
    (∀ v, D.componentAt v ≠ i) ↔ ∃ k, i = Sum.inr k := by
  constructor
  · rcases i with x | k
    · obtain ⟨v, hv⟩ := D.exists_componentAt_eq x
      exact fun h => (h v hv).elim
    · exact fun _ => ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩ v
    exact Sum.inl_ne_inr

end Canon.LinkDiagram
