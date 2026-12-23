import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Finite.Defs

open scoped NNReal

namespace Real

/-- A real number `x` is *ψ-approximable*, for an approximation function `ψ : ℕ → ℝ≥0`, when
the inequality `|x - a/q| < ψ(q)/q` has infinitely many solutions `(a, q)` with `a ∈ ℤ` and
`q ≥ 1`, no coprimality being asked of `(a, q)`. The set of such `x` is `W(ψ)` of Khintchine's
theorem.

Catalogue: nt-def-psi-approximable-number. -/
def IsPsiApproximable (ψ : ℕ → ℝ≥0) (x : ℝ) : Prop :=
  {aq : ℤ × ℕ | 0 < aq.2 ∧ |x - aq.1 / aq.2| < (ψ aq.2 : ℝ) / aq.2}.Infinite

/-- A real number `x` is *ψ-approximable in the Duffin–Schaeffer sense* (coprime
ψ-approximable), for an approximation function `ψ : ℕ → ℝ≥0`, when the inequality
`|x - a/q| < ψ(q)/q` has infinitely many solutions `(a, q)` with `a ∈ ℤ`, `q ≥ 1` and
`gcd(a, q) = 1`, that is, infinitely many reduced fractions `a/q` with `|x - a/q| < ψ(q)/q`.

Catalogue: nt-def-psi-approximable-number. -/
def IsCoprimePsiApproximable (ψ : ℕ → ℝ≥0) (x : ℝ) : Prop :=
  {aq : ℤ × ℕ | 0 < aq.2 ∧ Int.gcd aq.1 aq.2 = 1 ∧
    |x - aq.1 / aq.2| < (ψ aq.2 : ℝ) / aq.2}.Infinite

end Real
