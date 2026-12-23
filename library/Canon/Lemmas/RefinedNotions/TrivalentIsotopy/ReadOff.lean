/-
The Gauss diagram of a sliced picture of a signed trivalent tangle.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Basic
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.CouponMap
import Canon.Lemmas.WFoam.ToFoamMove

/-!
# The Gauss diagram of a sliced picture

A picture of a signed trivalent tangle is cut by horizontal lines into simple tangles.  The Gauss
diagram of the part of the picture below a horizontal line has a tangle end for every end of the
tangle at the bottom and one for every strand that meets the line, from left to right.  It is
continued from one line to the next: by a crossing, by a minimum, by a maximum or by a vertex.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.read`: the Gauss diagram of a word of simple tangles, with its
  closed components apart.
* `RefinedNotions.TrivalentIsotopy.gauss`: the Gauss diagram of a picture.
* `RefinedNotions.TrivalentIsotopy.IsNumbered`: the vertices and the closed components of a picture are
  numbered from zero.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered

/-! ### One elementary tangle -/

/-- An edge without crossings between the end `ε` and the tangle end `i`, at which it leaves the
diagram when `up` holds. -/
def edge (ε : End) (i : ℕ) (up : Bool) : Strand :=
  if up then (ε, [], End.tangle i) else (End.tangle i, [], ε)

/-- The diagram `d` continued by a crossing of the strands at its tangle ends `p` and `p + 1`, which
exchange their places.  The strand at `p` passes over when `o` holds and under otherwise, and the
crossing gets the name `c`. -/
def cross (p : ℕ) (o : Bool) (c : ℕ) (d : Diagram Bool) : Diagram Bool :=
  (insertAt (End.tangle p) (pieceMark o c)
    (insertAt (End.tangle (p + 1)) (legMark o c) d)).mapEnds
      (End.map (Equiv.swap p (p + 1)) id id)

/-- The diagram `d` continued by a minimum: a new edge between the new tangle ends `p` and `p + 1`,
directed upwards at `p` when `up` holds and at `p + 1` otherwise. -/
def cup (p : ℕ) (up : Bool) (d : Diagram Bool) : Diagram Bool :=
  let e := d.mapEnds (End.map (fun i => if i < p then i else i + 2) id id)
  (e.setStrands (edge (End.tangle (p + 1)) p up :: e.strands)).setEnds (d.ends + 2)

/-- The diagram `d` continued by the vertex `v` at its tangle end `p`: the edge there becomes the
leg `0` of the vertex, and new edges lead from its legs `2` and `1` to the new tangle ends `p` and
`p + 1`. -/
def vertex (p : ℕ) (v : Vertex) (d : Diagram Bool) : Diagram Bool :=
  let e := d.mapEnds fun ε => if ε = End.tangle p then End.leg v.number 0 else
    ε.map (fun i => if i < p then i else i + 1) id id
  (e.setStrands (edge (End.leg v.number 2) p (v.away 2) ::
    edge (End.leg v.number 1) (p + 1) (v.away 1) :: e.strands)).setEnds (d.ends + 1)

/-! ### Words of simple tangles -/

/-- What has been read: the Gauss diagram of the edges, without closed components, and the closed
components, each with its colour and the cyclic word of its marks. -/
abbrev Reading : Type := Diagram Bool × List (Label × List Mark)

/-- The reading continued by a simple tangle, when the tangle has `m` ends at the bottom.  The sign
of a crossing is that of its two directed strands.  A maximum joins two edges or closes a
component. -/
def readLayer (m : ℕ) (R : Reading) : SimpleTangle Label Vertex → Reading
  | (l, .inr (.inr (.inr (a, b, o))), _) =>
    ((cross (m + l.length) o R.1.chords.length R.1).setChords
      (R.1.chords ++ [(a.2 == b.2) == o]), R.2)
  | (l, .inr (.inr (.inl a)), _) => (cup (m + l.length) a.2 R.1, R.2)
  | (l, .inr (.inl a), _) =>
    let d := contract (m + l.length) (m + l.length + 1) R.1
    (d.setLoops [], d.loops.map (a.1, ·) ++ R.2)
  | (l, .inl v, _) => (vertex (m + l.length) v R.1, R.2)

/-- The reading of the row of ends `s`: vertical strands. -/
def readRow (s : List (TangleEnd Label)) : Reading :=
  (Diagram.mk (2 * s.length) [] 0
    (s.zipIdx.map fun a => edge (End.tangle a.2) (s.length + a.2) a.1.2) [] [], [])

/-- The reading of a word of simple tangles above the row of ends `s`.  The crossings are numbered
in the order in which they are met. -/
def read (s : List (TangleEnd Label)) (w : List (SimpleTangle Label Vertex)) : Reading :=
  w.foldl (readLayer s.length) (readRow s)

/-- The crossings of a word of simple tangles, in the order in which they are met: the strands on
the left and on the right below the crossing, and whether the first passes over the second. -/
def crossed (w : List (SimpleTangle Label Vertex)) :
    List (TangleEnd Label × TangleEnd Label × Bool) :=
  w.filterMap fun l => match l.2.1 with
    | .inr (.inr (.inr x)) => some x
    | _ => none

theorem crossed_append (w w' : List (SimpleTangle Label Vertex)) :
    crossed (w ++ w') = crossed w ++ crossed w' :=
  List.filterMap_append

theorem crossed_cons (l : SimpleTangle Label Vertex) (w : List (SimpleTangle Label Vertex)) :
    crossed (l :: w) = crossed [l] ++ crossed w :=
  crossed_append [l] w

/-- The vertices and the closed components of a picture are **numbered** from zero. -/
structure IsNumbered {s t : List (TangleEnd Label)} (w : Picture s t) : Prop where
  vertices : ((couponsOf w.1).map Vertex.number).Perm (List.range (couponsOf w.1).length)
  components : ((read s w.1).2.map Prod.fst).Perm
    ((List.range (read s w.1).2.length).map Label.loop)

/-- **The Gauss diagram of a picture.**  Its tangle ends are those at the bottom, from left to
right, followed by those at the top.  The vertices and the closed components of a numbered picture
keep their numbers, and the crossings are numbered from the bottom to the top. -/
def gauss {s t : List (TangleEnd Label)} (w : Picture s t) : Diagram Bool :=
  ((read s w.1).1.setLoops ((List.range (read s w.1).2.length).map fun k =>
    ((read s w.1).2.lookup (Label.loop k)).getD [])).setVertices
      ((List.range (couponsOf w.1).length).map fun n =>
        ((couponsOf w.1).find? fun v => v.number = n).elim true Vertex.sign)

theorem length_loops_gauss {s t : List (TangleEnd Label)} (w : Picture s t) :
    (gauss w).loops.length = (read s w.1).2.length :=
  (List.length_map _).trans List.length_range

theorem length_vertices_gauss {s t : List (TangleEnd Label)} (w : Picture s t) :
    (gauss w).vertices.length = (couponsOf w.1).length :=
  (List.length_map _).trans List.length_range

end RefinedNotions.TrivalentIsotopy
