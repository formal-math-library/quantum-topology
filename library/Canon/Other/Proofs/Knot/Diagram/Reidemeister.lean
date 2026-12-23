import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Logic.Relation

/-!
# Reidemeister moves on diagram codes

A move is given by the face that it acts on. The first move removes a monogon and the second a
bigon whose two sides lie one wholly over and one wholly under: in both cases the crossings are
erased and the strands run straight through the places where they were, so that free circles
arise by themselves. The third move slides a triangle: every crossing keeps its slots, and along
each of the three strands the two crossings change their order. Insertions are the inverse
relations, and a planar move is one between planar codes.

For the invariance of a function `f` of diagrams it is enough to show that `f` is equal on
isomorphic diagrams and on the two sides of each of the removals and of the triangle slide.
-/

namespace Canon

open Equiv (swap)

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

/-- Passes straight through the crossings in `S` and stays put at all the others. -/
def passThrough (S : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings × Fin 4) :
    Fin D.numCrossings × Fin 4 :=
  if x.1 ∈ S then D.opposite x else x

/-- `D'` is the diagram `D` with the crossings in `S` erased and the strands running straight
through them. The map `e` says which crossing of `D` each crossing of `D'` is; two slots of
`D'` share an edge when a path joins them in `D` through erased crossings alone, and circles
left without crossings become free circles, so the number of components is unchanged.
-/
def IsErasure (S : Finset (Fin D.numCrossings)) (D' : UnorientedDiagram)
    (e : Fin D'.numCrossings → Fin D.numCrossings) : Prop :=
  Function.Injective e ∧ (∀ c, c ∈ Set.range e ↔ c ∉ S) ∧
    (∀ x, Prod.map e id (D'.edge x) ∈ closureUnder D.edge (D.passThrough S) (Prod.map e id x)) ∧
    D'.numComponents = D.numComponents

/-- A kink at `c`: the adjacent slots `s`, `s + 1` are joined by an edge, which bounds a monogon.
The curl is positive when `s` is even. -/
def IsKink (c : Fin D.numCrossings) (s : Fin 4) : Prop := D.edge (c, s) = (c, s + 1)

/-- A removable bigon with corners `c ≠ d`: a face with two sides, one of which is over at both
ends and the other under at both ends. -/
def IsBigon (c d : Fin D.numCrossings) (s t : Fin 4) : Prop :=
  c ≠ d ∧ D.edge (c, s) = (d, t) ∧ D.edge (c, s + 3) = (d, t + 1) ∧
    (s : ℕ) % 2 = (t : ℕ) % 2

/-- A triangle that can be slid: a face with three different corners, whose side from `a` to `b`
is over at both ends, so that another side is under at both ends. -/
def IsTriangle (a b c : Fin D.numCrossings) (s t u : Fin 4) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.edge (a, s) = (b, t) ∧ D.edge (b, t + 1) = (c, u) ∧
    D.edge (c, u + 1) = (a, s + 3) ∧ (s : ℕ) % 2 = 1 ∧ (t : ℕ) % 2 = 1

/-- How the ends at the corners of a triangle move in the slide: on each of the three strands
the two crossings change places, each keeping the directions of its slots. -/
def triangleSlide (a b c : Fin D.numCrossings) (s t u : Fin 4) :
    Equiv.Perm (Fin D.numCrossings × Fin 4) :=
  swap (a, s + 2) (b, t) * swap (a, s) (b, t + 2) *
    (swap (b, t + 3) (c, u) * swap (b, t + 1) (c, u + 2)) *
    (swap (c, u + 3) (a, s + 3) * swap (c, u + 1) (a, s + 1))

/-- The first Reidemeister move: `D'` is `D` with one kink taken out. The kink may have either
sign and lie on either side.

-/
def IsReidemeisterOne (D' : UnorientedDiagram) : Prop :=
  ∃ c s e, D.IsKink c s ∧ D.IsErasure {c} D' e

/-- The framed first move: `D'` is `D` with two consecutive kinks taken out that have opposite
signs and lie on the same side of the strand.

-/
def IsFramedReidemeisterOne (D' : UnorientedDiagram) : Prop :=
  ∃ c d s t e, c ≠ d ∧ D.IsKink c s ∧ D.IsKink d t ∧ D.edge (c, s + 3) = (d, t + 2) ∧
    (s : ℕ) % 2 ≠ (t : ℕ) % 2 ∧ D.IsErasure {c, d} D' e

/-- The second Reidemeister move: `D'` is `D` with one removable bigon taken out.

-/
def IsReidemeisterTwo (D' : UnorientedDiagram) : Prop :=
  ∃ c d s t e, D.IsBigon c d s t ∧ D.IsErasure {c, d} D' e

/-- The third Reidemeister move: `D'` is `D` with one triangle slid, a strand passing the
crossing of the other two.
-/
def IsReidemeisterThree (D' : UnorientedDiagram) : Prop :=
  D'.numFreeCircles = D.numFreeCircles ∧
    ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4)
      (e : Fin D.numCrossings ≃ Fin D'.numCrossings),
      D.IsTriangle a b c s t u ∧
      ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
        D'.edge (Prod.map e id (D.triangleSlide a b c s t u x))

/-- A move of classical diagrams of one of the kinds in `R`, in either direction: up to
renumbering, two planar codes are related by `R`. -/
def PlanarStep (R : UnorientedDiagram → UnorientedDiagram → Prop)
    (D D' : UnorientedDiagram) : Prop :=
  ∃ D₁ D₂, D.IsIso D₁ ∧ D'.IsIso D₂ ∧ D₁.IsPlanar ∧ D₂.IsPlanar ∧ (R D₁ D₂ ∨ R D₂ D₁)

/-- One Reidemeister move between planar unoriented diagrams, in either direction.

-/
def ReidemeisterStep : UnorientedDiagram → UnorientedDiagram → Prop :=
  PlanarStep fun D D' => D.IsReidemeisterOne D' ∨ D.IsReidemeisterTwo D' ∨
    D.IsReidemeisterThree D'

/-- Reidemeister equivalence of unoriented diagrams: the equivalence relation generated by the
three moves and isomorphism of codes.

-/
def ReidemeisterEquiv : UnorientedDiagram → UnorientedDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨ D.ReidemeisterStep D'

/-- Regular isotopy of unoriented link diagrams on the sphere: equivalence by the second and third
moves and isotopy of the sphere.

-/
def RegularEquiv : UnorientedDiagram → UnorientedDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨
    PlanarStep (fun E E' => E.IsReidemeisterTwo E' ∨ E.IsReidemeisterThree E') D D'

/-- Framed Reidemeister equivalence of unoriented diagrams: equivalence by the framed first move
and the usual second and third moves.

-/
def FramedReidemeisterEquiv : UnorientedDiagram → UnorientedDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨
    PlanarStep (fun E E' => E.IsFramedReidemeisterOne E' ∨ E.IsReidemeisterTwo E' ∨
      E.IsReidemeisterThree E') D D'

end UnorientedDiagram

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The first Reidemeister move of oriented diagrams: `D'` is `D` with one kink taken out, every
orientation being allowed and the other crossings keeping their signs.

-/
def IsReidemeisterOne (D' : LinkDiagram) : Prop :=
  ∃ c s e, D.IsKink c s ∧ D.IsErasure {c} D'.toUnorientedDiagram e ∧
    ∀ x, D'.isPositive x = D.isPositive (e x)

/-- The framed first move of oriented diagrams: `D'` is `D` with two consecutive kinks taken out
that have opposite signs and lie on the same side of the strand.

-/
def IsFramedReidemeisterOne (D' : LinkDiagram) : Prop :=
  ∃ c d s t e, c ≠ d ∧ D.IsKink c s ∧ D.IsKink d t ∧ D.edge (c, s + 3) = (d, t + 2) ∧
    (s : ℕ) % 2 ≠ (t : ℕ) % 2 ∧ D.IsErasure {c, d} D'.toUnorientedDiagram e ∧
    ∀ x, D'.isPositive x = D.isPositive (e x)

/-- The second Reidemeister move of oriented diagrams: `D'` is `D` with one removable bigon
taken out, with every orientation of the two strands.

-/
def IsReidemeisterTwo (D' : LinkDiagram) : Prop :=
  ∃ c d s t e, D.IsBigon c d s t ∧ D.IsErasure {c, d} D'.toUnorientedDiagram e ∧
    ∀ x, D'.isPositive x = D.isPositive (e x)

/-- The third Reidemeister move of oriented diagrams: `D'` is `D` with one triangle slid; every
crossing keeps its sign, and every orientation of the three strands is allowed.
-/
def IsReidemeisterThree (D' : LinkDiagram) : Prop :=
  D'.numFreeCircles = D.numFreeCircles ∧
    ∃ (a b c : Fin D.numCrossings) (s t u : Fin 4)
      (e : Fin D.numCrossings ≃ Fin D'.numCrossings),
      D.IsTriangle a b c s t u ∧ (∀ x, D'.isPositive (e x) = D.isPositive x) ∧
      ∀ x, Prod.map e id (D.triangleSlide a b c s t u (D.edge x)) =
        D'.edge (Prod.map e id (D.triangleSlide a b c s t u x))

/-- A move of oriented classical diagrams of one of the kinds in `R`, in either direction: up to
renumbering, two planar codes are related by `R`. -/
def PlanarStep (R : LinkDiagram → LinkDiagram → Prop) (D D' : LinkDiagram) : Prop :=
  ∃ D₁ D₂ : LinkDiagram, D.IsIso D₁ ∧ D'.IsIso D₂ ∧ D₁.IsPlanar ∧ D₂.IsPlanar ∧
    (R D₁ D₂ ∨ R D₂ D₁)

/-- One oriented Reidemeister move between planar diagrams, in either direction.

-/
def ReidemeisterStep : LinkDiagram → LinkDiagram → Prop :=
  PlanarStep fun D D' => D.IsReidemeisterOne D' ∨ D.IsReidemeisterTwo D' ∨
    D.IsReidemeisterThree D'

/-- Reidemeister equivalence of oriented diagrams: the equivalence relation generated by the
three moves in all orientations and isomorphism of codes.

-/
def ReidemeisterEquiv : LinkDiagram → LinkDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨ D.ReidemeisterStep D'

/-- Regular isotopy of oriented diagrams on the sphere: equivalence by the second and third moves,
with any orientations of the strands, and isotopy of the sphere.

-/
def RegularEquiv : LinkDiagram → LinkDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨
    PlanarStep (fun E E' => E.IsReidemeisterTwo E' ∨ E.IsReidemeisterThree E') D D'

/-- Framed Reidemeister equivalence of oriented diagrams: equivalence by the framed first move
and the usual second and third moves.

-/
def FramedReidemeisterEquiv : LinkDiagram → LinkDiagram → Prop :=
  Relation.EqvGen fun D D' => D.IsIso D' ∨
    PlanarStep (fun E E' => E.IsFramedReidemeisterOne E' ∨ E.IsReidemeisterTwo E' ∨
      E.IsReidemeisterThree E') D D'

end LinkDiagram

end Canon
