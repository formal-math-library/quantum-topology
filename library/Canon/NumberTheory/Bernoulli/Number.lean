import Mathlib.NumberTheory.Bernoulli

/-!
# Bernoulli numbers

The Bernoulli numbers `B_n` in the normalisation `x / (e^x - 1) = ∑ B_n x^n / n!`, for which
`B_1 = -1/2`.
-/

/-- The `n`-th Bernoulli number `B_n`, a rational number: `n!` times the coefficient of `x^n` in
the power series `x / (e^x - 1)`, so that `x / (e^x - 1) = ∑ B_n x^n / n!` and `B_1 = -1/2`.
This is Mathlib's `bernoulli`.
See more: darmon-diamond-taylor-flt p.6
See more: ahr-sigma-orientation-ko-tmf p.29
See more: gilmer-masbaum-skein-surface-times-circle p.9
See more: ahr-sigma-orientation-ko-tmf p.29
See more: darmon-diamond-taylor-flt p.6 -/
def bernoulliNumber (n : ℕ) : ℚ :=
  bernoulli n
