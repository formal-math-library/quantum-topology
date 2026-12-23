import Canon.Alexander.NormalizedPolynomial
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The large colour expansion of the coloured Jones polynomials

Melvin, Morton and Rozansky expand the coloured Jones polynomials `J_K(n; q)` of a knot, with
value `1` on the unknot, at `q = e^h` with `x = q^n` held fixed: the coefficient of `h ^ j` is a
Laurent polynomial `P_j(x)` divided by the power `2 j + 1` of the Alexander polynomial.

## Main definitions

* `MelvinMorton.largeColourSeries Δ P n`: the series `∑_j P_j(e^{n h}) Δ(e^{n h})^{-(2j+1)} h^j`.
* `MelvinMorton.IsRozanskyExpansion K Δ P`: the polynomials `P_j` are those of the large colour
  expansion of the knot `K` with normalised Alexander polynomial `Δ`.
-/

open scoped Manifold LaurentPolynomial

open LaurentPolynomial

namespace MelvinMorton

/-- The series `∑_j P_j(e^{n h}) Δ(e^{n h})^{-(2 j + 1)} h^j` in `h`; the coefficient of `h ^ k`
only sees the `P_j` with `j ≤ k`. -/
noncomputable def largeColourSeries (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k + 1),
    PowerSeries.coeff (k - j)
      (eval₂ PowerSeries.C (PowerSeries.expUnitB n) (P j) *
        ((expExpansion (n : ℚ) Δ)⁻¹) ^ (2 * j + 1))

/-- The Laurent polynomials `P_j(x) ∈ ℚ[x, x⁻¹]` are the **Melvin–Morton–Rozansky polynomials**
of the knot `K` in the 3-sphere: with `Δ` its Alexander polynomial, normalised by
`Δ(x⁻¹) = Δ(x)` and `Δ(1) = 1`, we have `P_0 = 1` and, for every colour `n ≥ 1`, the coloured
Jones polynomial of `K` for the `n`-dimensional representation, with value `1` on the unknot, is
`∑_j P_j(x) Δ(x)^{-(2 j + 1)} h^j` at `q = e^h`, `x = q^n`, as a power series in `h`.

See more: gukov-manolescu-two-variable-series p.5; park-large-color-r p.1
Convention: `q` is that of Gukov and Manolescu (right-handed trefoil: `J_2 = q⁻¹ + q⁻³ - q⁻⁴`), `T = q^{1/4}` in `ColoredJones.ofLink`, so `q = e^h` is `T = e^{h/4}`; `P_j` is the coefficient of `h^j`, so the `P_j` of a source that writes `h^j / j!` is `j!` times this one. -/
def IsRozanskyExpansion (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) : Prop :=
  Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧ P 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      expExpansion (1 / 4 : ℚ) (ColoredJones.ofLink K n) = largeColourSeries Δ P n

end MelvinMorton
