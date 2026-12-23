/-
The modified Bernoulli numbers with their usual indexing, `b₂, b₄, b₆, …`.
-/
import Canon.NumberTheory.ModifiedBernoulli

/-!
# The modified Bernoulli numbers `b₂ₙ`

The series `(1 / 2) log (sinh (x / 2) / (x / 2))` is even, and the literature names only its
coefficients at the even exponents, `b₂ₙ` for `n ≥ 1`. This file gives that sequence its own
name, indexed by `n`, on top of `modifiedBernoulli`, which is indexed by the exponent.

## Main definitions

* `evenModifiedBernoulli`: the sequence `n ↦ b₂ₙ`.

The generating series `∑ b₂ₙ x ^ (2 n)`, the values `1 / 48`, `-1 / 5760`, `1 / 362880`, the
relation `b₂ₙ = B₂ₙ / (4 n (2 n)!)` and the alternation of the signs are proved in
`Canon.NumberTheory.ModifiedBernoulliEven.Sanity`.
-/

/-- The modified Bernoulli number `b₂ₙ`, as a function of `n`: the coefficient of `x ^ (2 n)`
in the power series `(1 / 2) log (sinh (x / 2) / (x / 2))`, that is, the entry of
`modifiedBernoulli` at the exponent `2 n`.

See more: cdm-vassiliev-book p.326
See more: bar-natan-le-thurston-wheels p.5
See more: chmutov-duzhin-kontsevich-integral p.10; cdm-vassiliev-book p.326; bar-natan-le-thurston-wheels p.5
Convention: the argument is the source's n, not the exponent 2n, so the values 1/48, -1/5760, 1/362880 sit at 1, 2, 3; at n = 0, outside the source's range n ≥ 1, the value is the constant coefficient of the series, which is 0; the series is the formal one over ℚ -/
noncomputable def evenModifiedBernoulli (n : ℕ) : ℚ :=
  modifiedBernoulli (2 * n)
