/-
The diagram code of a planar signed Gauss code.
-/
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Reidemeister.GaussCode

/-!
# The diagram code of a planar signed Gauss code

The arcs of a signed Gauss code (`Reidemeister.GaussCode.edge`) pair the ends of strands at its
crossings, but they need not be the arcs of a link diagram: a diagram code `Diagram.PD` is drawn
on the sphere.  A signed Gauss code is *planar* (`Reidemeister.GaussCode.Planar`) when its arcs
satisfy Euler's formula for the sphere; the codes read off curves in space are planar.  A planar
code `G` has the diagram code `Reidemeister.GaussCode.toPD`, with the directions of the strands
`Reidemeister.GaussCode.orientation`, and the local writhe of a crossing is its sign
(`Reidemeister.GaussCode.sign_orientation`).

These are auxiliary objects for proofs about diagrams read off curves in space; they are not
notions of their own.
-/

namespace Reidemeister

namespace GaussCode

variable {n : ℕ}

/-- A signed Gauss code whose crossings are numbered `0, …, n - 1` is planar when its arcs
satisfy Euler's formula for the sphere, so that they are the arcs of a link diagram.  This is a
class, so that the diagram code of a planar code `G` can be written `G.toPD`. -/
class Planar (G : GaussCode (Fin n)) : Prop where
  /-- Euler's formula for the arcs of the code. -/
  faceCount_edge : Diagram.faceCount G.edge G.edge_edge = n + 2 * Diagram.pieceCount G.edge

/-- The diagram code of a planar signed Gauss code whose crossings are numbered `0, …, n - 1`.  At
every crossing the upper strand runs through the darts `1` and `3`; the lower strand arrives at
dart `0` and leaves at dart `2`; the upper strand leaves at dart `1` if the crossing is positive
and at dart `3` if it is negative. -/
@[reducible] def toPD (G : GaussCode (Fin n)) [G.Planar] : Diagram.PD where
  numCrossings := n
  edge := G.edge
  edge_edge := G.edge_edge
  edge_ne := G.edge_ne
  isOver := Diagram.PD.overOfOdd fun _ => true
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := G.loops
  planar := ⟨⟨G.edge_edge, Planar.faceCount_edge⟩⟩

/-- The diagram of a signed Gauss code has the components without crossings of the code. -/
@[simp] theorem toPD_loops (G : GaussCode (Fin n)) [G.Planar] : G.toPD.loops = G.loops := rfl

/-- In the diagram of a signed Gauss code the darts of the upper strand are the darts `1`, `3`. -/
theorem toPD_isOver (G : GaussCode (Fin n)) [G.Planar] (d : Fin n × ZMod 4) :
    G.toPD.isOver d = slotUpper d.2 := by
  simp [Diagram.PD.overOfOdd, slotUpper]

/-- The orientation of the diagram of a signed Gauss code along which the passages follow each
other; the components without crossings are given the direction `true`. -/
def orientation (G : GaussCode (Fin n)) [G.Planar] : G.toPD.Orientation where
  out := G.dartOut
  out_edge := G.dartOut_edge
  out_opp := by
    rintro ⟨c, i⟩
    have key : ∀ (s : Bool) (i : ZMod 4), slotOut s (i + 2) = !slotOut s i := by decide
    exact key (G.sgn c) i
  loopDir _ := true

/-- The local writhe of a crossing of the diagram of a signed Gauss code is its sign. -/
theorem sign_orientation (G : GaussCode (Fin n)) [G.Planar] (c : Fin n) :
    G.toPD.sign G.orientation c = if G.sgn c then 1 else -1 := by
  have key : ∀ s : Bool,
      (if ((slotOut s 0 == slotOut s 1) != true) = true then (1 : ℤ) else -1) =
        if s then 1 else -1 := by decide
  exact key (G.sgn c)

end GaussCode

end Reidemeister
