import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Close

/-!
# Places and weights in the model of a cable

The ports and starts at a crossing form one block, in clockwise order, and the four ends at each
crossing of the cable another one, from the lower left. An edge inside a grid carries the cap
weight read from left to right, an edge between two grids the cap weight from its start, turned.
-/

namespace Canon.QHolonomicity

open BracketTransfer Loops

variable (D : LinkDiagram) (j : D.Component → ℕ)

/-- Whether the strand of a visit comes from the left below. -/
def isLeftVisit (v : Fin D.numCrossings × Bool) : Bool := D.isPositive v.1 == v.2

/-- The place of a point of the model among the ports and starts at its crossing of the diagram or
among the four ends at its crossing of the cable, clockwise. -/
def modelPlace : ModelPoint D j → ℤ
  | .inl (⟨v, k⟩, b) =>
    if isLeftVisit D v then (if b then (k : ℕ) else -((k : ℕ) : ℤ) - 1)
    else if b then (D.crossedCopies j v : ℤ) + (k : ℕ)
    else (D.crossedCopies j v : ℤ) + 2 * (D.strandCopies j v : ℤ) - 1 - (k : ℕ)
  | .inr (a, o) => if isLeftVisit D a.1 then (if o then 2 else 0) else if o then 1 else 3

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The weight of the edges of the model, turned by `e`. -/
def modelWeight (e : Fin D.numCrossings × Bool → ℤ) (t : Finset (ModelPoint D j)) : R :=
  (∏ q : Parallel D j, capWeight A (decide (lastPoint q ∈ t))
      (decide ((Sum.inl (q.next, false) : ModelPoint D j) ∈ t)) *
        ((turnWeight A (decide (lastPoint q ∈ t)) ^ e q.1 : Rˣ) : R)) *
    ∏ a : D.CableVisit j,
      if isLeftVisit D a.1 then capWeight A (decide (modelEdge (.inr (a, false)) ∈ t))
        (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
      else capWeight A (decide ((Sum.inr (a, false) : ModelPoint D j) ∈ t))
        (decide (modelEdge (.inr (a, false)) ∈ t))

variable {D j}

/-- The loops of every state of the cable are a sum over letters on the points of the model. -/
def HasModelWeight (e : Fin D.numCrossings × Bool → ℤ) : Prop :=
  ∀ B : Finset (Fin (D.cable j).numCrossings),
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ loops modelEdge (modelPairing D j B) Finset.univ =
      ∑ t ∈ (Finset.univ : Finset (ModelPoint D j)).powerset,
        arcProduct A Finset.univ (modelPlace D j) (modelPairing D j B) t * modelWeight D j A e t

end Canon.QHolonomicity
