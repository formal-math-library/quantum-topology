/-
Sliced pictures of signed trivalent tangles.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Label
import Canon.Published3.Tangle.RibbonGraphCat
import Canon.WFoam.Foam

/-!
# Sliced pictures of signed trivalent tangles

A signed trivalent tangle is drawn by a sliced diagram whose coupons are its vertices.  The vertices
and the closed components are numbered, as in the Gauss diagrams `WFoamB.Diagram`.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.Vertex`: the vertices, as coupons with one strand below and two
  strands above.
* `RefinedNotions.TrivalentIsotopy.Picture`: the sliced diagrams of signed trivalent tangles.
-/

namespace RefinedNotions.TrivalentIsotopy

open Published3

/-- A vertex of a signed trivalent tangle: its number, its sign and the directions of its edges. -/
structure Vertex where
  /-- The number of the vertex. -/
  number : ℕ
  /-- The sign, `true` for a positive vertex. -/
  sign : Bool
  /-- Whether the edge at a leg points away from the vertex. -/
  away : WFoamB.Leg → Bool

/-- The strand below a vertex, which is its leg `0`. -/
def Vertex.bot (v : Vertex) : List (TangleEnd Label) :=
  [(.edge, !v.away 0)]

/-- The strands above a vertex, from left to right: its legs `2` and `1`.  So the legs `0`, `1`, `2`
follow each other counterclockwise. -/
def Vertex.top (v : Vertex) : List (TangleEnd Label) :=
  [(.edge, v.away 2), (.edge, v.away 1)]

/-- The sliced diagrams of signed trivalent tangles with the ends `s` below and `t` above. -/
abbrev Picture (s t : List (TangleEnd Label)) : Type :=
  SlicedTangle Vertex.bot Vertex.top s t

end RefinedNotions.TrivalentIsotopy
