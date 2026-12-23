/-
Raw codes of tangle diagrams: crossings, end points, arcs and over/under data, with no condition
of planarity.
-/
import Canon.Tangle.PlanarDiagram

/-!
# Raw codes of tangle diagrams

A raw code has the data of the code `TangleB.PD` of a plane tangle diagram, the crossings with
their four cyclically ordered ends, the end points on the two lines, the arcs pairing all these,
the strand in front at each crossing and the number of closed components without crossings, but
it need not be the code of a diagram drawn in the strip: in general it is the code of a virtual
tangle diagram.  Raw codes are a tool of proofs.  A construction that produces the data of a code
from other data (a renaming of the end points, a crossing or a cup added at the boundary, the
code read off a tangle in space) lives here until its result is shown to be planar.

## Main definitions

* `TangleB.RawPD a b`: raw codes with `a` end points on the bottom line and `b` on the top line.
* `TangleB.RawPD.IsPlanar`: Euler's formula for the raw code drawn on the sphere.
* `TangleB.RawPD.Orientation`: a direction on every component of a raw code.
* `TangleB.PD.toRaw`, `TangleB.RawPD.toPD`: the raw code of a diagram code, and the diagram code
  of a planar raw code; `TangleB.RawPD.isPlanar_iff`: planarity of a raw code is the condition
  `TangleB.PD.IsPlanar` on its arcs.
-/

namespace TangleB

/-- A raw code with `a` end points on the bottom line, `b` end points on the top line and
`numCrossings` crossings.  The darts are the four ends `(c, 0)`, …, `(c, 3)` of strands at each
crossing `c` and the end points, `Sum.inl i` on the bottom line and `Sum.inr j` on the top line;
`edge` exchanges the two darts joined by an arc, `oddOver c` tells whether the strand through
`(c, 1)` and `(c, 3)` is in front, and `loops` counts the closed components without crossings.
No condition of planarity is imposed. -/
structure RawPD (a b : ℕ) where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The arc that starts at the dart `d` ends at the dart `edge d`. -/
  edge : (Fin numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) →
    (Fin numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)
  /-- Following an arc from its second end returns to its first end. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The two ends of an arc are different darts. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- Whether the strand through the ends `1` and `3` is in front. -/
  oddOver : Fin numCrossings → Bool
  /-- The number of closed components without crossings. -/
  loops : ℕ

namespace RawPD

variable {a b : ℕ}

/-- The crossings of a raw code. -/
abbrev Crossing (D : RawPD a b) : Type := Fin D.numCrossings

/-- The darts of a raw code: the ends of strands at the crossings, and the end points on the
bottom and top lines. -/
abbrev Dart (D : RawPD a b) : Type := (D.Crossing × ZMod 4) ⊕ (Fin a ⊕ Fin b)

/-- The end of the strand across the crossing from the end `x`. -/
def opp (D : RawPD a b) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 := (x.1, x.2 + 2)

/-- Whether an end at a crossing lies on the strand in front. -/
def isOver (D : RawPD a b) (x : D.Crossing × ZMod 4) : Bool :=
  (decide (x.2 = 1 ∨ x.2 = 3)) == D.oddOver x.1

/-- The arcs, as a permutation of the darts. -/
def edgePerm (D : RawPD a b) : Equiv.Perm D.Dart :=
  Function.Involutive.toPerm D.edge D.edge_edge

/-- The place of an end point on the boundary of the strip, read counterclockwise from the bottom
left corner. -/
def boundaryEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) Fin.revPerm).trans finSumFinEquiv

/-- The turn to the next dart counterclockwise about a vertex, for the raw code drawn on a closed
surface: the vertices are the crossings and one more vertex, to which the region outside the
strip is contracted and about which the end points follow each other in their clockwise order on
the boundary of the strip. -/
def rotPerm (D : RawPD a b) : Equiv.Perm D.Dart :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl D.Crossing) (finRotate 4))
    ((boundaryEquiv a b).trans ((finRotate (a + b)).symm.trans (boundaryEquiv a b).symm))

/-- The darts that are reached from a set `S` of darts in at most one step, along an arc or to
the next dart about a vertex. -/
def reachStep (D : RawPD a b) (S : Finset D.Dart) : Finset D.Dart :=
  S ∪ (S.image D.rotPerm ∪ S.image D.edge)

/-- The number of connected pieces of the raw code, the region outside the strip being contracted
to a vertex; closed components without crossings are not counted. -/
def numPieces (D : RawPD a b) : ℕ :=
  (Finset.univ.image fun d => D.reachStep^[Fintype.card D.Dart] {d}).card

/-- A raw code is planar when it can be drawn in the strip with its end points on the bottom and
top lines in their order: Euler's formula `V + F = E + 2 C` for the code drawn on the sphere, the
region outside the strip being contracted to one more vertex. -/
def IsPlanar (D : RawPD a b) : Prop :=
  Diagram.numCycles D.rotPerm + Diagram.numCycles (D.rotPerm * D.edgePerm) =
    Diagram.numCycles D.edgePerm + 2 * D.numPieces

instance (D : RawPD a b) : Decidable D.IsPlanar := inferInstanceAs (Decidable (_ = _))

/-- An orientation of a raw code: `out d` tells whether the strand is directed away from the
crossing, or from the end point, at the dart `d`; an arc is directed away from exactly one of its
two ends, a strand that arrives at a crossing on one side is directed away from it on the opposite
side, and each closed component without crossings carries one of its two directions. -/
structure Orientation (D : RawPD a b) where
  /-- Whether the strand is directed away from the crossing or end point at this dart. -/
  out : D.Dart → Bool
  /-- An arc is directed away from exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ x, out (Sum.inl (D.opp x)) = !out (Sum.inl x)
  /-- The direction of each closed component without crossings. -/
  loopDir : Fin D.loops → Bool

/-- A raw code is planar exactly when its arcs are a planar pairing of the darts: the condition
that a diagram code carries. -/
theorem isPlanar_iff (R : RawPD a b) : R.IsPlanar ↔ PD.IsPlanar R.edge :=
  ⟨fun h => ⟨R.edge_edge, h⟩, fun ⟨_, h⟩ => h⟩

/-- The diagram code of a planar raw code: the same crossings, arcs, strands in front and
loops. -/
def toPD (R : RawPD a b) (h : R.IsPlanar) : PD a b where
  numCrossings := R.numCrossings
  edge := R.edge
  edge_edge := R.edge_edge
  edge_ne := R.edge_ne
  oddOver := R.oddOver
  loops := R.loops
  planar := R.isPlanar_iff.1 h

end RawPD

namespace PD

variable {a b : ℕ}

/-- The raw code of a diagram code: the same crossings, arcs, strands in front and loops. -/
def toRaw (D : PD a b) : RawPD a b :=
  ⟨D.numCrossings, D.edge, D.edge_edge, D.edge_ne, D.oddOver, D.loops⟩

/-- The raw code of a diagram code is planar. -/
theorem isPlanar_toRaw (D : PD a b) : D.toRaw.IsPlanar :=
  D.toRaw.isPlanar_iff.2 D.planar

/-- The raw code of the diagram code of a planar raw code is the raw code itself. -/
theorem toRaw_toPD (R : RawPD a b) (h : R.IsPlanar) : (R.toPD h).toRaw = R :=
  rfl

/-- The diagram code of the raw code of a diagram code is the diagram code itself. -/
theorem toPD_toRaw (D : PD a b) : D.toRaw.toPD D.isPlanar_toRaw = D :=
  rfl

/-- A diagram code is determined by its raw code. -/
theorem toRaw_injective : Function.Injective (toRaw : PD a b → RawPD a b) := by
  rintro ⟨n, e, h1, h2, ov, l, pl⟩ ⟨n', e', h1', h2', ov', l', pl'⟩ h
  cases h
  rfl

/-- The orientation of the raw code given by an orientation of a diagram code. -/
def Orientation.toRaw {D : PD a b} (o : D.Orientation) : D.toRaw.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The orientation of a diagram code given by an orientation of its raw code. -/
def Orientation.ofRaw {D : PD a b} (o : D.toRaw.Orientation) : D.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- Passing to the raw code and back gives the orientation again. -/
theorem Orientation.ofRaw_toRaw {D : PD a b} (o : D.Orientation) :
    Orientation.ofRaw o.toRaw = o :=
  rfl

/-- Passing to the diagram code and back gives the orientation again. -/
theorem Orientation.toRaw_ofRaw {D : PD a b} (o : D.toRaw.Orientation) :
    (Orientation.ofRaw o).toRaw = o :=
  rfl

end PD

end TangleB
