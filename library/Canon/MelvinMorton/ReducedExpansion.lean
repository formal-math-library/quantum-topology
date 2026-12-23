/-
The Melvin–Morton expansion of a knot in powers of the colour and of `q - 1`.
-/
import Canon.ColoredJones.OfLink
import Canon.MelvinMorton.IntegralExpansion

/-!
# The Melvin–Morton expansion in powers of the colour and of `q - 1`

The reduced coloured Jones polynomials `V_N(K; q)`, `N = 1, 2, …`, of a knot `K` in the 3-sphere
are Laurent polynomials in `q` with integer coefficients, with the value `1` on the unknot. After
the substitution `q = 1 + h` the coefficient of `hⁿ` in `V_N(K; q)` depends on the colour `N` as
a polynomial in `N²`, and the Melvin–Morton expansion of the knot is the double series
`∑_{m,n} D_{m,n}(K) N^{2m} hⁿ` of the coefficients of these polynomials.

## Main definition

* `MelvinMorton.reducedExpansionCoeff K m n`: the coefficient `D_{m,n}(K)` of `N^{2m} hⁿ` in the
  Melvin–Morton expansion of the knot `K`.

That the polynomials exist for every knot, and with them the expansion, is proved in
`Canon.Lemmas.MelvinMorton.ColourExpansion`.
-/

open scoped Manifold

namespace MelvinMorton

open Classical in
/-- The coefficient `D_{m,n}(K)` of the **Melvin–Morton expansion** of a knot `K` in the
3-sphere, the expansion of its coloured Jones polynomials in powers of the colour `N` and of
`h = q - 1`. For `N = 1, 2, …` let `V_N(K; q)` be the reduced coloured Jones polynomial of `K`:
the unframed Jones polynomial of `K` coloured by the representation of dimension `N`, divided by
its value `[N]` on the unknot. It is a Laurent polynomial in `q` with integer coefficients, and
the substitution `q = 1 + h` turns it into a power series `∑ₙ c_n(K, N) hⁿ` with integer
coefficients. For each `n` the numbers `c_n(K, N)`, `N ≥ 1`, are the values at `N²` of one
polynomial with rational coefficients, and `D_{m,n}(K)` is the coefficient of its `m`-th power:
`c_n(K, N) = ∑_m D_{m,n}(K) N^{2m}` for every colour `N ≥ 1`, where for each `n` only finitely
many `D_{m,n}(K)` are different from `0`. The Melvin–Morton expansion of `K` is the double series
`∑_{m,n} D_{m,n}(K) N^{2m} hⁿ`.

The polynomial `V_N(K; q)` is read off `ColoredJones.ofLink K N`, which is written in the
variable `T = q^{1/4}`: it is the Laurent polynomial `V` that gives `ColoredJones.ofLink K N` when
its variable is replaced by `T⁴`. A polynomial is determined by its values at the squares of the
positive integers, so at most one polynomial has the values `c_n(K, N)`, and every knot has one.
The variable `q` is a formal one, so that the contribution of the trivial connection to
`V_N(K; q)`, which the source expands, is `V_N(K; q)` itself.

See more: gukov-a-polynomial p.46
See more: gukov-a-polynomial p.45
See more: gukov-a-polynomial p.46
Convention: `K` is a smooth knot in `S³ ⊂ ℝ⁴`; the colour `N` is the dimension of the representation; `q = T⁴` for the variable `T = q^{1/4}` in which `ColoredJones.ofLink` is written, so that the right-handed trefoil has `V_2 = q⁻¹ + q⁻³ - q⁻⁴`; `D_{m,n}(K)` is 0 if no unique polynomial exists, which happens for no knot. -/
noncomputable def reducedExpansionCoeff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m n : ℕ) : ℚ :=
  if h : ∃! P : Polynomial ℚ, ∀ N : ℕ, 1 ≤ N → ∃ V : LaurentPolynomial ℤ,
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 4 * k) V = ColoredJones.ofLink K N ∧
        ((PowerSeries.coeff n (expandAtOne V) : ℤ) : ℚ) = P.eval ((N : ℚ) ^ 2)
  then h.choose.coeff m else 0

end MelvinMorton
