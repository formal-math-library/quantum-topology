/-
Modified Bernoulli numbers, the coefficients of the wheels element of Jacobi diagrams and
of the square root of the Duflo function.
-/
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Modified Bernoulli numbers

The rational numbers `b n` with `∑ b n x ^ n = (1 / 2) log (sinh (x / 2) / (x / 2))`.
They are the coefficients of the wheels element `Ω = exp (∑ b (2 n) ω (2 n))` of open Jacobi
diagrams and of `j ^ (1 / 2)` for the Duflo function `j`.

## Main definitions

* `PowerSeries.sinhHalfDivHalf`: the power series `sinh (x / 2) / (x / 2)` over `ℚ`.
* `modifiedBernoulli`: the sequence `b`.

The values `b 2 = 1 / 48`, `b 4 = -1 / 5760`, `b 6 = 1 / 362880`, the vanishing at odd indices
and the relation `b n = B n / (2 * n * n !)` with the Bernoulli numbers are proved in
`Canon.NumberTheory.ModifiedBernoulli.Sanity`.
-/

/-- The power series `sinh (x / 2) / (x / 2) = (e ^ (x / 2) - e ^ (-x / 2)) / x` over `ℚ`:
its `n`-th coefficient is the `(n + 1)`-st coefficient of `e ^ (x / 2) - e ^ (-x / 2)`, where
`e ^ (a x)` is the exponential series rescaled by `a`. -/
noncomputable def PowerSeries.sinhHalfDivHalf : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1)
    (PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)
      - PowerSeries.rescale (-(1 / 2) : ℚ) (PowerSeries.exp ℚ))

/-- The modified Bernoulli numbers: `modifiedBernoulli n` is the coefficient of `x ^ n` in the
power series `(1 / 2) log (sinh (x / 2) / (x / 2))`. The logarithm is the formal one, written
out: `log (1 + u) = u - u ^ 2 / 2 + u ^ 3 / 3 - ⋯` at `u = sinh (x / 2) / (x / 2) - 1`, summed
over `1 ≤ k ≤ n` only, since `u ^ k` has no term below `x ^ k`.

See more: bar-natan-le-thurston-wheels p.5; cdm-vassiliev-book p.326; cdm-vassiliev-book p.327
Convention: indexed by the exponent n over all naturals, so the source's b_2n is the entry at 2n, and the entries at 0 and at odd n are the zero coefficients of the same even series; log(1+u) is written out as the sum of (-1)^(k+1) u^k/k over 1 ≤ k ≤ n, the later terms having no x^n -/
noncomputable def modifiedBernoulli (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((1 / 2 : ℚ) • ∑ k ∈ Finset.Icc 1 n,
    ((-1 : ℚ) ^ (k + 1) / k) • (PowerSeries.sinhHalfDivHalf - 1) ^ k)
