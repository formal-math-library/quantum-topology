/-
Tangle diagram codes without end points are link diagram codes.
-/
import Canon.Lemmas.Tangle.LinkDiagram

/-!
# Tangle diagram codes without end points

A link diagram code is a tangle diagram code with no end points on either line
(`TangleB.PD.ofLinkCode`), and every tangle diagram code without end points is one of these
(`TangleB.PD.toLinkCode`, `TangleB.PD.ofLinkCode_toLinkCode`): the two kinds of codes, and their
orientations, correspond bijectively.

The proofs are those for raw codes in `Canon.Lemmas.Tangle.Raw.LinkCode` and
`Canon.Lemmas.Tangle.LinkDiagram`: a raw code without end points is planar as a tangle code
exactly when it is planar as a link code.

## Main definitions and results

* `TangleB.PD.ofLinkCode`: a link diagram code as a tangle diagram code without end points.
* `TangleB.PD.toLinkCode`: the link diagram code of a tangle diagram code without end points.
* `TangleB.PD.toLinkCode_ofLinkCode`, `TangleB.PD.ofLinkCode_toLinkCode`: the two passages are
  inverse to each other.
* `TangleB.PD.Orientation.toLinkCode`: the same for orientations, a bijection
  (`TangleB.PD.Orientation.toLinkCode_bijective`).
-/

namespace TangleB

namespace PD

/-- The arcs of a link diagram code are drawn in the strip: they are the arcs of a plane tangle
diagram without end points. -/
theorem isPlanar_map_edge (D : Diagram.PD) :
    PD.IsPlanar (n := D.numCrossings) (a := 0) (b := 0) (Sum.map D.edge id) :=
  (RawPD.ofLinkCode D).isPlanar_iff.1 (RawPD.isPlanar_ofLinkCode D)

/-- A link diagram code as a tangle diagram code without end points: the same crossings, arcs,
strands in front and closed components without crossings. -/
abbrev ofLinkCode (D : Diagram.PD) : PD 0 0 where
  numCrossings := D.numCrossings
  edge := Sum.map D.edge id
  edge_edge := by
    rintro (d | p)
    · exact congrArg Sum.inl (D.edge_edge d)
    · rfl
  edge_ne := by
    rintro (d | p) h
    · exact D.edge_ne d (Sum.inl_injective h)
    · exact isEmptyElim p
  oddOver := D.oddOver
  loops := D.loops
  planar := isPlanar_map_edge D

/-- The raw code of the tangle diagram code of a link diagram code. -/
theorem toRaw_ofLinkCode (D : Diagram.PD) : (ofLinkCode D).toRaw = RawPD.ofLinkCode D :=
  rfl

/-- The link diagram code of a tangle diagram code without end points: the same crossings, arcs,
strands in front and closed components without crossings. -/
def toLinkCode (D : PD 0 0) : Diagram.PD :=
  D.toRaw.toLinkCode D.isPlanar_toRaw

/-- A link diagram code is recovered from the tangle diagram code without end points that it
gives. -/
theorem toLinkCode_ofLinkCode (D : Diagram.PD) : (ofLinkCode D).toLinkCode = D :=
  RawPD.toLinkCode_ofLinkCode D

/-- A tangle diagram code without end points is recovered from its link diagram code. -/
theorem ofLinkCode_toLinkCode (D : PD 0 0) : ofLinkCode D.toLinkCode = D :=
  toRaw_injective (RawPD.ofLinkCode_toLinkCode D.toRaw D.isPlanar_toRaw)

/-- The orientation of the link diagram code given by an orientation of a tangle diagram code
without end points. -/
def Orientation.toLinkCode {D : PD 0 0} (o : D.Orientation) : D.toLinkCode.Orientation :=
  o.toRaw.toLinkCode D.isPlanar_toRaw

/-- The orientations of a tangle diagram code without end points are the orientations of its
link diagram code. -/
theorem Orientation.toLinkCode_bijective (D : PD 0 0) :
    Function.Bijective fun o : D.Orientation => o.toLinkCode :=
  (RawPD.Orientation.toLinkCode_bijective D.toRaw D.isPlanar_toRaw).comp
    ⟨fun _ _ h => congrArg Orientation.ofRaw h, fun o => ⟨Orientation.ofRaw o, rfl⟩⟩

end PD

end TangleB
