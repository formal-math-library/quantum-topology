/-
Two link diagrams with four crossings that differ by a third Reidemeister move.
-/
import Canon.Diagram.Basic
import Canon.Diagram.TriangleMove
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Mathlib.Data.Fin.VecNotation

/-!
# A strand slid across a crossing

The standard diagram of the figure-eight knot with one crossing changed has a face with three
sides at its last three crossings whose strands lie in three layers.  This file gives the code of
that diagram, the code of the diagram with the top strand slid across the crossing of the two other
strands, and the correspondence of the two codes, for tests and counter-proofs.

## Main definitions

* `StatementNotions.SlidStrand.source`, `StatementNotions.SlidStrand.target`: the two diagrams;
* `StatementNotions.SlidStrand.a`, `b`, `c` and `x`, `y`, `z`: the crossings of the triangle of the
  first diagram, and the corners of the triangle;
* `StatementNotions.SlidStrand.names`, `StatementNotions.SlidStrand.ends`: the crossings and the ends
  of arcs of the second diagram that those of the first become;
* `StatementNotions.SlidStrand.isOmega3At`: the second diagram is the first after the third move.
-/

namespace StatementNotions

namespace SlidStrand

open Diagram Diagram.Example

/-- The standard diagram of the figure-eight knot with the crossing `2` changed. -/
def source : PD :=
  ⟨4, figureEightEdge, figureEightEdge_edge, figureEightEdge_ne,
    PD.overOfOdd ![true, true, false, true], PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram after the move. -/
def targetEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (3, 2)
  | (0, 1) => (1, 1)
  | (0, 2) => (1, 0)
  | (0, 3) => (3, 3)
  | (1, 0) => (0, 2)
  | (1, 1) => (0, 1)
  | (1, 2) => (2, 3)
  | (1, 3) => (3, 0)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (3, 1)
  | (2, 3) => (1, 2)
  | (3, 0) => (1, 3)
  | (3, 1) => (2, 2)
  | (3, 2) => (0, 0)
  | (3, 3) => (0, 3)

/-- `targetEdge` exchanges the two ends of every arc. -/
theorem targetEdge_edge : ∀ d, targetEdge (targetEdge d) = d := by decide

/-- The two ends of an arc of `targetEdge` are different darts. -/
theorem targetEdge_ne : ∀ d, targetEdge d ≠ d := by decide

instance : Fact (IsPlanarPairing targetEdge) := ⟨by decide⟩

/-- The diagram `source` with the strand through the crossings `1` and `2` slid across the
crossing `3`. -/
def target : PD :=
  ⟨4, targetEdge, targetEdge_edge, targetEdge_ne,
    PD.overOfOdd ![true, false, true, true], PD.overOfOdd_rot _, 0⟩

/-- The first crossing of the top strand with the strands below. -/
def a : source.Crossing := (1 : Fin 4)

/-- The second crossing of the top strand with the strands below. -/
def b : source.Crossing := (2 : Fin 4)

/-- The crossing of the two strands below. -/
def c : source.Crossing := (3 : Fin 4)

/-- The corner of the triangle at `b`, on the over strand. -/
def x : source.Dart := ((2 : Fin 4), 0)

/-- The corner of the triangle at `c`, on the under strand. -/
def y : source.Dart := ((3 : Fin 4), 2)

/-- The corner of the triangle at `a`, on the under strand. -/
def z : source.Dart := ((1 : Fin 4), 0)

/-- The crossing of `target` that a crossing of `source` becomes: `1` and `2` are exchanged. -/
def names : source.Crossing ≃ target.Crossing := Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- The table of `ends`. -/
def endsTable : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, i) => (0, i)
  | (1, 0) => (3, 1)
  | (1, 1) => (1, 2)
  | (1, 2) => (3, 3)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (3, 0)
  | (2, 2) => (2, 1)
  | (2, 3) => (3, 2)
  | (3, 0) => (1, 1)
  | (3, 1) => (2, 0)
  | (3, 2) => (1, 3)
  | (3, 3) => (2, 2)

/-- The end of an arc of `target` that an end of an arc of `source` becomes. -/
def ends : source.Dart → target.Dart := endsTable

/-- The diagram `target` is `source` after the third move at the triangle with corners `x`, `y`,
`z`. -/
theorem isOmega3At : source.IsOmega3At target x y z names (fun _ => 0) ends := by
  unfold PD.IsOmega3At
  decide

/-! ### Another numbering of the crossings -/

/-- The exchange of the names of the crossings `0` and `1`, on darts. -/
def exchange (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 := (Equiv.swap 0 1 d.1, d.2)

/-- The arcs of `source` after the exchange of names. -/
def renamedSourceEdge (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 :=
  exchange (figureEightEdge (exchange d))

/-- The arcs of `target` after the exchange of names. -/
def renamedTargetEdge (d : Fin 4 × ZMod 4) : Fin 4 × ZMod 4 := exchange (targetEdge (exchange d))

instance : Fact (IsPlanarPairing renamedSourceEdge) := ⟨by decide⟩

instance : Fact (IsPlanarPairing renamedTargetEdge) := ⟨by decide⟩

/-- The diagram `source` with the names of the crossings `0` and `1` exchanged, so that the crossing
off the triangle is `1`. -/
def renamedSource : PD :=
  ⟨4, renamedSourceEdge, by decide, by decide, PD.overOfOdd ![true, true, false, true],
    PD.overOfOdd_rot _, 0⟩

/-- The diagram `target` with the names of the crossings `0` and `1` exchanged. -/
def renamedTarget : PD :=
  ⟨4, renamedTargetEdge, by decide, by decide, PD.overOfOdd ![false, true, true, true],
    PD.overOfOdd_rot _, 0⟩

/-- The crossing of `renamedTarget` that a crossing of `renamedSource` becomes. -/
def renamedNames : renamedSource.Crossing ≃ renamedTarget.Crossing :=
  Equiv.swap (0 : Fin 4) (2 : Fin 4)

/-- The end of an arc of `renamedTarget` that an end of an arc of `renamedSource` becomes. -/
def renamedEnds : renamedSource.Dart → renamedTarget.Dart :=
  fun u => exchange (endsTable (exchange u))

/-- The corner of the triangle of `renamedSource` that `u` becomes by the exchange of names. -/
def renamedCorner (u : source.Dart) : renamedSource.Dart := exchange u

/-- The diagram `renamedTarget` is `renamedSource` after the third move. -/
theorem isOmega3At_renamed :
    renamedSource.IsOmega3At renamedTarget (renamedCorner x) (renamedCorner y) (renamedCorner z)
      renamedNames (fun _ => 0) renamedEnds := by
  unfold PD.IsOmega3At
  decide

end SlidStrand

end StatementNotions
