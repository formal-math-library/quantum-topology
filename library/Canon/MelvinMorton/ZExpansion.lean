/-
The `z`-expansion of the reduced coloured Jones polynomials of a knot.
-/
import Canon.MelvinMorton.ReducedExpansion
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The `z`-expansion of the reduced coloured Jones polynomials

The reduced coloured Jones polynomials `V_N(K)` of a knot `K`, `N = 1, 2, …` the dimension of the
colour, have the Melvin–Morton expansion `V_N(K) = ∑ D_{m,n}(K) N^{2m} hⁿ` in powers of
`h = q - 1`, with the coefficients `MelvinMorton.reducedExpansionCoeff`, and `D_{m,n}(K) = 0` for
`2m > n`. Gathering the powers of `N h` gives `V_N(K) = ∑ₘ (∑ⱼ D_{m,j+2m}(K) hʲ) (N h)^{2m}`.
For `z = q^{N/2} - q^{-N/2}` one has `N h = 2 log(√(1 + z²/4) + z/2) · h / log(1 + h)`, which
turns the expansion into a power series in `h` whose coefficients are power series in `z²`.

## Main definition

* `MelvinMorton.zExpansion K n`: the series `V^{(n)}(K, z) = ∑ₘ d_m^{(n)}(K) z^{2m}`, the
  coefficient of `hⁿ` in this expansion.
-/

open scoped Manifold

namespace MelvinMorton

open PowerSeries

/-- The series `2 log(√(1 + z²/4) + z/2) = z - z³/24 + ⋯` in `z`: twice the formal logarithm of
the series `√(1 + z²/4) + z/2`, whose constant term is `1`. The square root is the binomial
series of exponent `1/2` at `z²/4`. -/
noncomputable def zLogSeries : ℚ⟦X⟧ :=
  2 * logOf
    (PowerSeries.subst ((1 / 4 : ℚ) • (X : ℚ⟦X⟧) ^ 2) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) +
      (1 / 2 : ℚ) • (X : ℚ⟦X⟧))

/-- The series `h / log(1 + h) = 1 + h/2 - h²/12 + ⋯` in `h`: the inverse of the series
`log(1 + h) / h = ∑ⱼ (-1)ʲ hʲ / (j + 1)`. -/
noncomputable def hOverLog : ℚ⟦X⟧ :=
  (PowerSeries.mk fun j => coeff (j + 1) (log ℚ))⁻¹

/-- The series `∑ⱼ D_{m,j+2m}(K) hʲ` in `h`, the factor of `(N h)^{2m}` in the Melvin–Morton
expansion of the reduced coloured Jones polynomials of the knot `K`. -/
noncomputable def lineSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => reducedExpansionCoeff K m (j + 2 * m)

/-- The **`z`-expansion** `V^{(n)}(K, z) = ∑ₘ d_m^{(n)}(K) z^{2m}` of the reduced coloured Jones
polynomials `V_N(K)` of a knot `K`: the coefficient of `hⁿ`, `h = q - 1`, when the Melvin–Morton
expansion `V_N(K) = ∑ D_{m,n}(K) N^{2m} hⁿ` is rewritten with `z = q^{N/2} - q^{-N/2}` in place
of `N`.

As `D_{m,n}(K) = 0` for `2m > n`, the expansion is `∑ₘ Gₘ(h) (N h)^{2m}` with
`Gₘ(h) = ∑ⱼ D_{m,j+2m}(K) hʲ`. The product `N h` is `S(z) B(h)`, where
`S(z) = 2 log(√(1 + z²/4) + z/2) = z + ⋯` and `B(h) = h / log(1 + h)`, so that
`V_N(K) = ∑ₘ Gₘ(h) B(h)^{2m} S(z)^{2m}`. Collecting the powers of `h`,
`V_N(K) = ∑ₙ V^{(n)}(K, z) hⁿ` with `V^{(n)}(K, z) = ∑ₘ aₙₘ S(z)^{2m}`, where `aₙₘ` is the
coefficient of `hⁿ` in `Gₘ(h) B(h)^{2m}`. This is a power series in `z` with even powers only,
and `d_m^{(n)}(K)` is its coefficient of `z^{2m}`.

See more: gukov-a-polynomial p.46
See more: gukov-a-polynomial p.47
See more: gukov-a-polynomial p.47
See more: gukov-a-polynomial p.46
Convention: `K` is a smooth knot in `S³ ⊂ ℝ⁴`; `q` is that of `MelvinMorton.reducedExpansionCoeff`, the fourth power `T⁴` of the variable `T = q^{1/4}` in which `ColoredJones.ofLink` is written (right-handed trefoil: `V_2 = q⁻¹ + q⁻³ - q⁻⁴`), and `h = q - 1`; the value is a power series in `X = z` with rational coefficients, and `d_m^{(n)}(K)` is its coefficient of `X ^ (2 * m)`. -/
noncomputable def zExpansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.subst (zLogSeries ^ 2)
    (PowerSeries.mk fun m => coeff n (lineSeries K m * hOverLog ^ (2 * m)))

end MelvinMorton
