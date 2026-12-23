/-
The Kauffman polynomial computed from a link diagram that is cut into rows.
-/
import Canon.Diagram.Sliced
import Canon.LinkPoly.Kauffman

/-!
# The Kauffman polynomial of a row diagram

A link diagram in general position with respect to the height can be cut by horizontal lines
into rows, each with a single crossing, maximum or minimum beside vertical strands.  Such a
picture is a word of `Diagram.Elementary` pieces, and `Diagram.Sliced.toPD` reads off its code.
This file states Kauffman's two-variable polynomial for these pictures: his invariant `Λ` of
regular isotopy as a function of closed row diagrams, and the polynomial `a ^ (-w(D)) * Λ(D)` of
an oriented closed row diagram `D` with writhe `w(D)`.

## Main definitions

* `Diagram.IsClosedRowDiagram w`: the word `w` is a link diagram cut into rows with one piece
  other than a vertical strand in each row.
* `LinkPoly.IsRowKauffmanLambda a z Λ`: the function `Λ` on words is Kauffman's invariant of
  regular isotopy on the closed row diagrams.
* `LinkPoly.IsRowKauffmanPolynomial a z F`: the function `F` on oriented words is the Kauffman
  polynomial on the oriented closed row diagrams.

The last two are properties of a function.  That such functions exist, and that their values on
the closed row diagrams with at least one component are determined, are theorems
(`LinkPoly.exists_isKauffmanLambda`, `LinkPoly.IsKauffmanLambda.eq_of_isPlanar`).
-/

namespace Diagram

/-- The word `w` is a closed row diagram: a sliced link diagram, with no end points at the top of
its first row or at the bottom of its last row, in which every row has exactly one elementary
piece that is not a vertical strand.  That piece is a crossing `crossPos` or `crossNeg` of two
neighbouring strands, a maximum `max`, whose two ends lie on the lower side of the row, or a
minimum `min`, whose two ends lie on the upper side.  The word without rows is the empty
diagram. -/
def IsClosedRowDiagram (w : List (List Elementary)) : Prop :=
  IsSliced w 0 0 ∧ ∀ s ∈ w, s.countP (fun e => e ≠ Elementary.id) = 1

/-- Whether a word is a closed row diagram can be decided row by row. -/
instance IsClosedRowDiagram.instDecidable (w : List (List Elementary)) :
    Decidable (IsClosedRowDiagram w) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Diagram

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The function `Λ` on words of elementary pieces is Kauffman's invariant of regular isotopy,
with parameters `a` and `z`, on the closed row diagrams: on every closed row diagram `D` it is
the value, on the code of `D`, of a function on unoriented link diagrams with the rules of
`LinkPoly.IsKauffmanLambda`.  So `Λ` takes the same value on closed row diagrams whose codes
agree up to a relabelling or differ by a second or third Reidemeister move, it is `1` on a circle
without crossings, it is multiplied by `a` when a curl whose crossing has writhe `+1` is added and
by `a⁻¹` for a curl of writhe `-1`, and `Λ(D₊) + Λ(D₋) = z (Λ(D₀) + Λ(D∞))` for closed row
diagrams that differ at one crossing as the two crossings and the two smoothings.  The values of
`Λ` on other words are not constrained. -/
def IsRowKauffmanLambda (a : Rˣ) (z : R) (Λ : List (List Elementary) → R) : Prop :=
  ∃ Λ₀ : PD → R, IsKauffmanLambda a z Λ₀ ∧
    ∀ D : List (List Elementary), IsClosedRowDiagram D → Λ D = Λ₀ (Sliced.toPD D)

/-- The function `F` on oriented words of elementary pieces, with values in a commutative ring,
is the two-variable Kauffman polynomial with parameters `a` and `z` in its form for row diagrams:
on every closed row diagram `D` with an orientation `o` it is `a ^ (-w(D)) * Λ(D)`.  Here the
writhe `w(D)` is the sum of the signs of the crossings of the oriented diagram
(`Diagram.Sliced.writhe`), and `Λ` is Kauffman's invariant of regular isotopy of closed row
diagrams (`LinkPoly.IsRowKauffmanLambda`), which does not see the orientation.  A row diagram is
a picture of a link cut into rows with one crossing, maximum or minimum each, and the Kauffman
polynomial of an oriented link is the value of `F` on an oriented closed row diagram of the link.

See more: cdm-vassiliev-book p.59
See more: cdm-vassiliev-book p.60
Convention: a property of functions of oriented closed row diagrams (source: `F(L)`, read off a diagram of the link `L`) over any commutative ring with a unit `a` (source: Laurent polynomials in `a`, `z`); moves are read on the code `Diagram.Sliced.toPD`; the diagram without rows is not constrained. -/
def IsRowKauffmanPolynomial (a : Rˣ) (z : R)
    (F : List (List Elementary) × List (List Bool) → R) : Prop :=
  ∃ Λ : List (List Elementary) → R, IsRowKauffmanLambda a z Λ ∧
    ∀ (D : List (List Elementary)) (o : List (List Bool)), IsClosedRowDiagram D →
      Sliced.IsOrientation D o → F (D, o) = (a ^ (-Sliced.writhe D o) : Rˣ) * Λ D

end LinkPoly
