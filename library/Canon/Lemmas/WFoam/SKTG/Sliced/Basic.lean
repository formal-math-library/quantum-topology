/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.WFoam.SKTG.Isotopy.Moves
import Canon.Lemmas.WFoam.SKTG.Sliced.Links
import Canon.Published3.Tangle.CouponIsotopy

/-!
# The Gauss diagram of a sliced diagram of a trivalent graph

A framed trivalent graph with ends is drawn in the plane and cut by horizontal lines into simple
tangles, with a coupon above three strands for every vertex. This file reads off its Gauss diagram:
on the way up, the crossings, maxima, minima and vertices cut the strands into pieces, and the Gauss
diagram is the one with these pieces. The minima are marked so that every closed component has a
mark, and these marks are erased in the end.

## Main definitions

* `WFoamB.SKTG.Sliced.pieces`: the pieces of the strands.
* `WFoamB.SKTG.Sliced.Draws`: a sliced diagram has a given Gauss diagram.
-/

namespace WFoamB.SKTG.Sliced

open WFoamB.Diagram Published3 _root_.Diagram.Layered

variable {I : Type*}

/-- The lower end of a piece of a strand, and whether the strand runs upwards there. -/
abbrev Foot : Type := Port × Bool

/-- The piece from its lower end `a` to its upper end `q`, in the direction of the strand. -/
def piece (a : Foot) (q : Port) : Port × Port :=
  if a.2 then (a.1, q) else (q, a.1)

/-- The pieces that end at the elementary tangle number `j`; the list begins with the lower ends of
the pieces that reach it from below. -/
def ending (j : ℕ) : ElementaryTangle I ℕ → List Foot → List (Port × Port)
  | .inl v, a :: b :: c :: _ =>
    [piece a (.inr (.leg v 0)), piece b (.inr (.leg v 1)), piece c (.inr (.leg v 2))]
  | .inr (.inl _), a :: b :: _ => [piece b a.1]
  | .inr (.inr (.inr (_, _, o))), a :: b :: _ =>
    [piece a (.inl (pieceMark o j, !a.2)), piece b (.inl (pieceMark (!o) j, !b.2))]
  | _, _ => []

/-- The lower ends of the pieces above the elementary tangle number `j`, and to the right of it; the
list is that of the lower ends of the pieces below, and to the right of it. -/
def feet (j : ℕ) : ElementaryTangle I ℕ → List Foot → List Foot
  | .inl _, _ :: _ :: _ :: L => L
  | .inr (.inl _), _ :: _ :: L => L
  | .inr (.inr (.inl x)), L => (.inl (.over j, x.2), x.2) :: (.inl (.over j, !x.2), !x.2) :: L
  | .inr (.inr (.inr (_, _, o))), a :: b :: L =>
    (.inl (pieceMark (!o) j, b.2), b.2) :: (.inl (pieceMark o j, a.2), a.2) :: L
  | _, L => L

/-- The lower ends of the pieces that a horizontal line above the simple tangle `l` meets, when `L`
are those below it. -/
def next (L : List Foot) (l : SimpleTangle I ℕ × ℕ) : List Foot :=
  L.take l.1.1.length ++ feet l.2 l.1.2.1 (L.drop l.1.1.length)

/-- The lower ends of the pieces that a horizontal line above the simple tangles `W` meets, when `L`
are those below them. -/
def row (L : List Foot) (W : List (SimpleTangle I ℕ × ℕ)) : List Foot :=
  W.foldl next L

/-- The pieces that end at the simple tangles `W`. -/
def pieces : List Foot → List (SimpleTangle I ℕ × ℕ) → List (Port × Port)
  | _, [] => []
  | L, l :: W => ending l.2 l.1.2.1 (L.drop l.1.1.length) ++ pieces (next L l) W

/-- The lower ends of the pieces that start at the row of ends `s`, which are numbered from left to
right. -/
def start (s : List (TangleEnd I)) : List Foot :=
  s.zipIdx.map fun a => (.inr (.tangle a.2), a.1.2)

/-- The pieces that stop at the upper row of ends, numbered from `n` on, when `L` are their lower
ends. -/
def finish (n : ℕ) (L : List Foot) : List (Port × Port) :=
  (L.zipIdx n).map fun a => piece a.1 (.inr (.tangle a.2))

/-- The marks at a simple tangle, each with the colour of its strand: the two passages through a
crossing, or the mark at a minimum. -/
def coloured (l : SimpleTangle I ℕ × ℕ) : List (Mark × I) :=
  match l.1.2.1 with
  | .inr (.inr (.inl x)) => [(.over l.2, x.1)]
  | .inr (.inr (.inr (x, y, o))) => [(pieceMark o l.2, x.1), (pieceMark (!o) l.2, y.1)]
  | _ => []

/-- The numbers of the minima. -/
def minima (W : List (SimpleTangle I ℕ × ℕ)) : List ℕ :=
  W.filterMap fun l => match l.1.2.1 with
    | .inr (.inr (.inl _)) => some l.2
    | _ => none

/-- The numbers of the crossings, each with the sign of the crossing. -/
def signs (W : List (SimpleTangle I ℕ × ℕ)) : List (ℕ × Bool) :=
  W.filterMap fun l => match l.1.2.1 with
    | .inr (.inr (.inr (x, y, o))) => some (l.2, o == (x.2 == y.2))
    | _ => none

/-- `D` is the Gauss diagram, with marks at the minima, of the sliced diagram `W` above the row of
ends `s`: its simple tangles have different numbers, its vertices the signs `vs`, its crossings the
signs `σ` and its closed components the colours `c`, and it has `n` ends. -/
structure Marked (n : ℕ) (vs : List Bool) (c : List I) (s : List (TangleEnd I)) (σ : ℕ → Bool)
    (W : List (SimpleTangle I ℕ × ℕ)) (D : Diagram Bool) : Prop where
  ends : D.ends = n
  vertices : D.vertices = vs
  caps : D.caps = 0
  links : (links D).Perm (pieces (start s) W ++ finish s.length (row (start s) W))
  loops : List.Forall₂ (fun w i => ∃ x ∈ w, (x, i) ∈ W.flatMap coloured) D.loops c
  nodup : (W.map Prod.snd).Nodup
  sign : ∀ a ∈ signs W, σ a.1 = a.2

/-- `d` is the Gauss diagram of the sliced diagram `T` of a framed trivalent graph, in which `vs`
are the signs of the vertices and `c` the colours of the closed components. -/
def Draws (vs : List Bool) (c : List I) {bot top : ℕ → List (TangleEnd I)}
    {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) (d : Diagram Bool) : Prop :=
  ∃ (W : List (SimpleTangle I ℕ × ℕ)) (σ : ℕ → Bool) (D : Diagram Bool) (f : ℕ → ℕ),
    W.map Prod.fst = T.1 ∧ Marked (s.length + t.length) vs c s σ W D ∧
      Numbers f σ (without (minima W) D) d

end WFoamB.SKTG.Sliced
