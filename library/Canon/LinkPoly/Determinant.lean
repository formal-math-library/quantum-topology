/-
The determinant of a link, read off the Jones polynomial of an oriented diagram at minus one.
-/
import Canon.LinkPoly.Jones
import Mathlib.Analysis.Complex.Basic

/-!
# The determinant of a link from the Jones polynomial

The Jones polynomial `V` of an oriented link is a Laurent polynomial in `t ^ (1 / 2)`.  At
`t = -1`, with the square root `t ^ (1 / 2) = -i`, its value is a complex number, which is also
the value of the Conway polynomial of the link at `z = 2 i`.  The absolute value of this number
is the determinant of the link.

## Main definitions

* `LinkPoly.determinant D o`: the determinant of the link with the oriented diagram `(D, o)`, the
  real number `|V(-1)|`.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

/-- The **determinant** of the oriented link with the diagram `D`, directed by `o`: the absolute
value of the complex number `V(-1)` obtained from the Jones polynomial `V` of `(D, o)`, a Laurent
polynomial in `t ^ (1 / 2)`, by giving `t ^ (1 / 2)` the value `-i`, so that `t = -1`,
`t ^ (-1 / 2) = i` and `t ^ (-1 / 2) - t ^ (1 / 2) = 2 i`.  For a diagram of a link of the
3-sphere the number `V(-1)` is also the value `C(2 i)` of the Conway polynomial `C(z)` of the
link, so that the determinant is `|V(-1)| = |C(2 i)|`; it depends on the link only.

See more: cdm-vassiliev-book p.65
See more: cdm-vassiliev-book p.65
Convention: the link is given by an oriented diagram, and the variable of the Jones polynomial is t ^ (1 / 2) = A ^ (-2); the value is a real number; the empty diagram, whose Jones polynomial is set to 1, gets the value 1. -/
noncomputable def determinant (D : PD) (o : D.Orientation) : ℝ :=
  ‖eval₂ (Int.castRingHom ℂ) (Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
    (jones D o)‖

end LinkPoly
