import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Knot.Tangle.Generic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Codes of plane diagrams of tangles

A code is the diagram of a tangle with a generic projection when its crossings are the double
points, with the upper branch and the sign as in the projection, and its edges are the pieces of
the components between consecutive double points or ends. A code represents every tangle
isotopic to one that it is the diagram of.
-/

noncomputable section

namespace Canon

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- A parameter of a component whose projection is shared with another one. -/
def IsDoublePoint (p : T.Component × ℝ) : Prop :=
  ∃ q : T.Component × ℝ, q.2 ∈ T.domain q.1 ∧
    ¬(q.1 = p.1 ∧ ∃ k : ℤ, p.2 = q.2 + k) ∧ T.Meets q p

/-- The parameter of a boundary point, the points being numbered round the strip. -/
def boundaryParam (i : Fin (n + m)) : T.Component × ℝ :=
  let p := T.endpoint.symm ((stripBoundaryEquiv n m).symm i)
  (Sum.inl p.1, ((p.2 : ℕ) : ℝ))

end Tangle

namespace VirtualTangleDiagram

variable {n m : ℕ} (D : VirtualTangleDiagram (n + m))

/-- An edge leaves at this place: at slot `2`, at the slot where the upper strand leaves, or at
an inward boundary point. -/
def isOutgoing : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → Bool :=
  Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward

/-- The code `D` is the plane diagram of the tangle `T`: the projection is generic and the two
branches at each crossing can be placed on `T` so that they are exactly the double points, the
upper one nearer to the eye and with the right sign, each inward boundary point being the start
of an arc, each edge leading from one crossing or end to the next along the component, and the
free circles counting the circles without double points.

-/
def IsProjectionOf (T : Tangle n m) : Prop :=
  T.IsGeneric ∧ ∃ strand : Fin D.numCrossings × Bool → T.Component × ℝ,
    Function.Injective strand ∧
    (∀ p, p ∈ Set.range strand ↔ p.2 ∈ T.domain p.1 ∧ T.IsDoublePoint p) ∧
    (∀ c, T.Meets (strand (c, true)) (strand (c, false)) ∧
      T.IsOver (strand (c, true)) (strand (c, false)) ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (T.shadow (strand (c, true)).1) (strand (c, true)).2)
          (deriv (T.shadow (strand (c, false)).1) (strand (c, false)).2))) ∧
    (∀ i, D.isInward i = true ↔ (T.boundaryParam i).2 = 0) ∧
    (let pos : (Fin D.numCrossings × Fin 4) ⊕ Fin (n + m) → T.Component × ℝ :=
        Sum.elim (fun y => strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) T.boundaryParam
      ∀ x, D.isOutgoing x = true →
        (pos (D.edge x)).1 = (pos x).1 ∧
        ∃ (δ : ℝ) (k : ℤ), 0 < δ ∧ δ ≤ 1 ∧ (pos x).2 + δ = (pos (D.edge x)).2 + k ∧
          (∀ a, (pos x).1 = Sum.inl a → k = 0) ∧
          ∀ u ∈ Set.Ioo (pos x).2 ((pos x).2 + δ), ¬ T.IsDoublePoint ((pos x).1, u)) ∧
    D.numFreeCircles = Nat.card {i : Fin T.numCircles // ∀ x, (strand x).1 ≠ Sum.inr i}

/-- A diagram code represents an oriented tangle when it is the diagram of a tangle isotopic
to it.
-/
def Represents (T : Tangle n m) : Prop := ∃ T' : Tangle n m, T.IsIsotopic T' ∧ D.IsProjectionOf T'

end VirtualTangleDiagram

/-- An unoriented code represents a tangle when, oriented in some way, it represents the tangle
with some of its components reversed.
-/
def UnorientedVirtualTangleDiagram.Represents {n m : ℕ} (D : UnorientedVirtualTangleDiagram (n + m))
    (T : Tangle n m) : Prop :=
  ∃ D' : VirtualTangleDiagram (n + m), D'.toUnorientedVirtualTangleDiagram.IsIso D ∧
    ∃ r s, D'.Represents (T.reverseComponents r s)

end Canon
