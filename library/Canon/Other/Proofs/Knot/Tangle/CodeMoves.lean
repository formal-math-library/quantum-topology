import Canon.Other.Proofs.Knot.Tangle.Diagram
import Mathlib.GroupTheory.Perm.Basic

/-!
# Reidemeister moves on diagrams of oriented tangles

The moves on codes of tangle diagrams are those on codes of link diagrams with the boundary points
left where they are: a kink or a bigon is taken out by running the strands straight through its
crossings, and a triangle is slid by exchanging the two crossings on each of its three strands.
-/

namespace Canon

open Equiv (swap)

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b)

/-- Passes straight through the crossings in `S` and stays put at all other places. -/
def passThrough (S : Finset (Fin D.numCrossings))
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) : (Fin D.numCrossings × Fin 4) ⊕ Fin b :=
  Sum.elim (fun y => if y.1 ∈ S then D.opposite (.inl y) else .inl y) Sum.inr x

/-- `D'` is `D` with the crossings in `S` erased and the strands running straight through them;
`e` says which crossing of `D` each crossing of `D'` is. -/
def IsErasure (S : Finset (Fin D.numCrossings)) (D' : UnorientedVirtualTangleDiagram b)
    (e : Fin D'.numCrossings → Fin D.numCrossings) : Prop :=
  Function.Injective e ∧ (∀ c, c ∈ Set.range e ↔ c ∉ S) ∧
    (∀ x, Sum.map (Prod.map e id) id (D'.edge x) ∈
      closureUnder D.edge (D.passThrough S) (Sum.map (Prod.map e id) id x)) ∧
    D'.numComponents = D.numComponents

/-- An edge joins two neighbouring slots of one crossing and so bounds a monogon. -/
def IsKink (c : Fin D.numCrossings) (s : Fin 4) : Prop :=
  D.edge (.inl (c, s)) = .inl (c, s + 1)

/-- A face with two sides and two different corners, one side over at both ends and the other
under at both ends. -/
def IsBigon (c d : Fin D.numCrossings) (s t : Fin 4) : Prop :=
  c ≠ d ∧ D.edge (.inl (c, s)) = .inl (d, t) ∧ D.edge (.inl (c, s + 3)) = .inl (d, t + 1) ∧
    (s : ℕ) % 2 = (t : ℕ) % 2

/-- A face with three sides and three different corners, the side from `a` to `e` over at both
ends. -/
def IsTriangle (a e c : Fin D.numCrossings) (s t u : Fin 4) : Prop :=
  a ≠ e ∧ e ≠ c ∧ c ≠ a ∧ D.edge (.inl (a, s)) = .inl (e, t) ∧
    D.edge (.inl (e, t + 1)) = .inl (c, u) ∧ D.edge (.inl (c, u + 1)) = .inl (a, s + 3) ∧
    (s : ℕ) % 2 = 1 ∧ (t : ℕ) % 2 = 1

/-- How the places move when a triangle is slid: on each strand the two crossings change places,
the boundary points stay. -/
def triangleSlide (a e c : Fin D.numCrossings) (s t u : Fin 4) :
    Equiv.Perm ((Fin D.numCrossings × Fin 4) ⊕ Fin b) :=
  Equiv.sumCongr (swap (a, s + 2) (e, t) * swap (a, s) (e, t + 2) *
    (swap (e, t + 3) (c, u) * swap (e, t + 1) (c, u + 2)) *
    (swap (c, u + 3) (a, s + 3) * swap (c, u + 1) (a, s + 1))) (Equiv.refl _)

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- The first Reidemeister move of oriented tangle diagrams: `D'` is `D` with one kink taken out,
of either sign and on either side, the boundary points staying where they are and the other
crossings keeping their signs.

-/
def IsReidemeisterOne (D' : VirtualTangleDiagram b) : Prop :=
  D'.isInward = D.isInward ∧ ∃ c s e, D.IsKink c s ∧
    D.IsErasure {c} D'.toUnorientedVirtualTangleDiagram e ∧ ∀ x,
        D'.isPositive x = D.isPositive (e x)

/-- The second Reidemeister move of oriented tangle diagrams: `D'` is `D` with one bigon taken out
that has one side over at both ends, with every orientation of the two strands, the boundary
points staying where they are.

-/
def IsReidemeisterTwo (D' : VirtualTangleDiagram b) : Prop :=
  D'.isInward = D.isInward ∧ ∃ c d s t e, D.IsBigon c d s t ∧
    D.IsErasure {c, d} D'.toUnorientedVirtualTangleDiagram e ∧ ∀ x,
        D'.isPositive x = D.isPositive (e x)

/-- The third Reidemeister move of oriented tangle diagrams: `D'` is `D` with one triangle slid,
every crossing keeping its sign and the boundary points staying where they are; every orientation
of the three strands is allowed.
-/
def IsReidemeisterThree (D' : VirtualTangleDiagram b) : Prop :=
  D'.numFreeCircles = D.numFreeCircles ∧ D'.isInward = D.isInward ∧
    ∃ (a d c : Fin D.numCrossings) (s t u : Fin 4)
      (e : Fin D.numCrossings ≃ Fin D'.numCrossings),
      D.IsTriangle a d c s t u ∧ (∀ x, D'.isPositive (e x) = D.isPositive x) ∧
      ∀ x, Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u (D.edge x)) =
        D'.edge (Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u x))

/-- One oriented Reidemeister move inside the disc between tangle diagrams, in either direction:
up to renumbering of the crossings, two planar codes with the same directions at the boundary
points are related by one of the three moves.

-/
def ReidemeisterStep (D D' : VirtualTangleDiagram b) : Prop :=
  ∃ D₁ D₂ : VirtualTangleDiagram b, D.IsIso D₁ ∧ D'.IsIso D₂ ∧ D₁.IsPlanar ∧ D₂.IsPlanar ∧
    (D₁.IsReidemeisterOne D₂ ∨ D₁.IsReidemeisterTwo D₂ ∨ D₁.IsReidemeisterThree D₂ ∨
      D₂.IsReidemeisterOne D₁ ∨ D₂.IsReidemeisterTwo D₁ ∨ D₂.IsReidemeisterThree D₁)

end VirtualTangleDiagram

end Canon
