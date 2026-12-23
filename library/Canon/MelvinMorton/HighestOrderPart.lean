import Canon.ColoredJones.Braid
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat

/-!
# The highest order part of the coloured Jones polynomial

The coloured Jones polynomials `J^k` of a knot, `k = 1, 2, …`, expanded as power series in `h`,
have the property that the coefficient of `hⁿ` in `J^k`, divided by `k`, is a polynomial in `k`
of degree at most `n`. The coefficients of `kⁿ` in these polynomials form the highest order part
of the coloured Jones polynomial, a power series in `h`.

* `MelvinMorton.familyHighestOrderPart J` is the series of the top coefficients of a family `J`
  of power series indexed by the colour `k`.
* `MelvinMorton.highestOrderPart m w` is the highest order part of the coloured Jones
  polynomial of the knot that is the closure of the braid word `w` on `m` strands.
-/

namespace MelvinMorton

/-- The series `∑ b_{n,n} hⁿ` of the top coefficients of a family of power series `J k` in `h`
with rational coefficients, indexed by the colour `k = 1, 2, …`. If there are numbers
`b_{n,0}, …, b_{n,n}` such that the coefficient of `hⁿ` in `J k`, divided by `k`, equals
`∑_{0 ≤ j ≤ n} b_{n,j} k^j` for every `k ≥ 1`, then the coefficient of `hⁿ` in the series is
`b_{n,n}`; such numbers are unique. For an `n` at which the coefficients of `hⁿ`, divided by
`k`, are not a polynomial in `k` of degree at most `n`, the coefficient of `hⁿ` in the series
is zero. -/
noncomputable def familyHighestOrderPart (J : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  open Classical in
  PowerSeries.mk fun n =>
    if h : ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
        PowerSeries.coeff n (J k) / k = ∑ j ∈ Finset.range (n + 1), b j * (k : ℚ) ^ j
    then h.choose n else 0

/-- The highest order part `MM = ∑ b_{n,n} hⁿ` of the coloured Jones polynomial of a knot, the
closure of the braid word `w` on `m` strands. Let `J^k`, `k = 1, 2, …`, be the unframed
coloured Jones polynomial of the knot for the `k`-dimensional representation, with the quantum
integer of `k` as its value on the unknot, written as a power series in `h` with `q = e^h`. The
coefficient of `hⁿ` in `J^k`, divided by `k`, is a polynomial `∑_{0 ≤ j ≤ n} b_{n,j} k^j` in `k`
of degree at most `n`, and the coefficient of `hⁿ` in the highest order part is the top
coefficient `b_{n,n}` of this polynomial.

See more: cdm-vassiliev-book p.409
Convention: the knot is the closure of the braid of a word, from which `J^k` is computed as a Laurent polynomial in `T` with `T⁴` the inverse of the book's `q`, so `q = e^h` is `T = e^{-h/4}`; a coefficient that, divided by `k`, is no polynomial in `k` of degree at most `n` gives zero; no knot has one. -/
noncomputable def highestOrderPart (m : ℕ) (w : List (Fin (m - 1) × Bool)) : PowerSeries ℚ :=
  familyHighestOrderPart fun k =>
    LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)

end MelvinMorton
