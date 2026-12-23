import Canon.Alexander.ConwayPolynomial
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The Alexander–Conway power series

The Conway polynomial `C(K)(t)` of a knot `K` becomes a power series in `h` with the symbol of
the Conway polynomial as its weight system after the substitution `t = e^{h/2} - e^{-h/2}` and
multiplication by `h / (e^{h/2} - e^{-h/2})`.  The Melvin–Morton conjecture identifies the
inverse of this series with the highest order part of the coloured Jones polynomials.  Here
the knot is the closure of a braid `β`, which has at least one strand, and its Conway polynomial
is `Burau.conwayPolynomial β`.

* `MelvinMorton.expHalfSub` is the series `e^{h/2} - e^{-h/2} = h + h³/24 + …`.
* `MelvinMorton.hDivExpHalfSub` is the series `h / (e^{h/2} - e^{-h/2}) = 1 - h²/24 + …`.
* `MelvinMorton.alexanderConwaySeries β` is the Alexander–Conway power series
  `h / (e^{h/2} - e^{-h/2}) · C(e^{h/2} - e^{-h/2})` of the closure of the braid `β`, with
  Conway polynomial `C`.
-/

namespace MelvinMorton

/-- The power series `e^{h/2} - e^{-h/2} = h + h³/24 + h⁵/1920 + …` of `ℚ⟦h⟧`. -/
noncomputable def expHalfSub : PowerSeries ℚ :=
  PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) -
    PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)

/-- The power series `h / (e^{h/2} - e^{-h/2}) = 1 - h²/24 + 7h⁴/5760 - …` of `ℚ⟦h⟧`: the
inverse of the series `(e^{h/2} - e^{-h/2}) / h`, whose `n`-th coefficient is the `(n + 1)`-st
coefficient of `e^{h/2} - e^{-h/2}`. -/
noncomputable def hDivExpHalfSub : PowerSeries ℚ :=
  (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) expHalfSub)⁻¹

/-- The Alexander–Conway power series `A(K)` of the closure `K` of a braid `β` on at least one
strand: the element `h / (e^{h/2} - e^{-h/2}) · C(K)(e^{h/2} - e^{-h/2})` of `ℚ⟦h⟧`, obtained
from the Conway polynomial `C(K)(t)` of the closed braid by substituting
`t = e^{h/2} - e^{-h/2}` and multiplying by `h / (e^{h/2} - e^{-h/2})`.  It has the value
`h / (e^{h/2} - e^{-h/2})` on the unknot and satisfies the skein relation
`A(L₊) - A(L₋) = (e^{h/2} - e^{-h/2}) A(L₀)`.  The source, which introduces `A` in its
Section 11.2.4 as a limit of quantum invariants, states the Melvin–Morton conjecture for the
series with these two relations, its equations (11.2.4.1) and (11.2.4.2), and obtains the
formula from them and the definition of the Conway polynomial.

See more: cdm-vassiliev-book p.409
Convention: The book's `A` of equations (11.2.4.1-2), shown there to equal h/(e^{h/2} - e^{-h/2}) C(e^{h/2} - e^{-h/2}), is taken in this closed form; the knot is the closure of a braid, C its `Burau.conwayPolynomial`. Non-empty links, the closures of braids on `m ≥ 1` strands, get the same formula. -/
noncomputable def alexanderConwaySeries {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    PowerSeries ℚ :=
  hDivExpHalfSub *
    Polynomial.eval₂ (Int.castRingHom (PowerSeries ℚ)) expHalfSub (Burau.conwayPolynomial β)

end MelvinMorton
