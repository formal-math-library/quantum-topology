import Canon.Braid.Closure
import Canon.ColoredJones.Braid
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The coefficients `b_{n,j}` of the coloured Jones polynomial of a knot

The unframed coloured Jones polynomials `J^k(K)`, `k = 1, 2, …`, of a knot `K`, with the value
`[k]` on the unknot, become power series in `h` after the substitution `q = e^h`. For every `n`
the coefficient of `hⁿ` in `J^k(K)`, divided by the colour `k`, depends on `k` as a polynomial of
degree at most `n`.

## Main definitions

* `MelvinMorton.expansionCoeff K n j`: the coefficient `b_{n,j}(K)` of `k^j` in this polynomial.
* `MelvinMorton.series K`: the Melvin–Morton series `MM(K) = ∑ₙ b_{n,n}(K) hⁿ` of the knot, the
  series of the top coefficients.

The polynomial `J^k(K)` is read off a braid word whose closed braid is the knot
(`ColoredJones.unnormalized`). That every knot has such a word, that all its words give the same
polynomials and that the coefficients of `hⁿ`, divided by `k`, are polynomials in `k` of degree at
most `n` is proved in `Canon.Lemmas.MelvinMorton.KnotCoefficients`. The series of a braid word,
`MelvinMorton.highestOrderPart`, is the Melvin–Morton series of the knot that the word presents.
-/

open scoped Manifold

namespace MelvinMorton

open Classical in
/-- The coefficient `b_{n,j}(K)` of the coloured Jones polynomial of a knot `K`. For
`k = 1, 2, …` let `J^k(K)` be the unframed coloured Jones polynomial of `K` for the irreducible
representation of `sl₂` of dimension `k`, with the value `[k]` on the unknot, and let `J^k_n(K)`
be the coefficient of `hⁿ` when `J^k(K)` is written as a power series in `h` with `q = e^h`.
Then `J^k_n(K) / k` is a polynomial of degree at most `n` in the colour `k`, and the numbers
`b_{n,0}(K), …, b_{n,n}(K)` are its coefficients:
`J^k_n(K) / k = ∑_{0 ≤ j ≤ n} b_{n,j}(K) k^j` for every `k ≥ 1`.

The polynomial `J^k(K)` is `ColoredJones.unnormalized k m w` for a braid word `w` on `m` strands
whose braid has `K` as a closure, and the identity is asked of all such words. Every knot is a
closure of a braid, and braid words with the same closure have the same polynomials, so exactly
one sequence of coefficients that stops after the index `n` satisfies it.

See more: cdm-vassiliev-book p.409
See more: cdm-vassiliev-book p.409
Convention: `K` is a smooth knot in `ℝ³`, presented by any braid word whose closed braid is isotopic to it; `J^k(K)` is a Laurent polynomial in `T` with `T⁴` the inverse of the book's `q`, so `q = e^h` is `T = e^{-h/4}`; `b_{n,j}(K)` is 0 for `j > n`, and 0 if no unique coefficients exist, as for no knot. -/
noncomputable def expansionCoeff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n j : ℕ) : ℚ :=
  if h : ∃! b : ℕ → ℚ, (∀ i, n < i → b i = 0) ∧
      ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K → ∀ k : ℕ, 1 ≤ k →
          PowerSeries.coeff n
              (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
            ∑ i ∈ Finset.range (n + 1), b i * (k : ℚ) ^ i
  then h.choose j else 0

/-- The **Melvin–Morton series** `MM(K) = ∑ₙ b_{n,n}(K) hⁿ` of a knot `K`, the highest order part
of its coloured Jones polynomial. The coefficient of `hⁿ` in the unframed coloured Jones
polynomial `J^k(K)` at `q = e^h`, divided by the colour `k`, is the polynomial
`∑_{0 ≤ j ≤ n} b_{n,j}(K) k^j` in `k` with the coefficients `MelvinMorton.expansionCoeff K n j`,
and the coefficient of `hⁿ` in the series is the top one, `b_{n,n}(K)`.

See more: cdm-vassiliev-book p.409
See more: cdm-vassiliev-book p.409
Convention: the knot, the polynomials `J^k` and the variable `h` are those of `MelvinMorton.expansionCoeff`: a smooth knot in `ℝ³`, and `q = e^h` for the book's `q`. -/
noncomputable def series
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    PowerSeries ℚ :=
  PowerSeries.mk fun n => expansionCoeff K n n

end MelvinMorton
