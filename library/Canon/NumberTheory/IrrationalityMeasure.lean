/-
Irrational real numbers of finite irrationality measure.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.Irrational

/-!
# Irrational numbers of finite irrationality measure

An irrational real number `a` has finite irrationality measure when its distance to every
rational `p / q` is bounded below by a fixed negative power of the denominator:
`C * q ^ (-μ) ≤ |a - p / q|` for suitable constants `C, μ > 0`. These are exactly the irrational
numbers that are not Liouville numbers; the name Diophantine number is also in use.

## Main definitions

* `Real.HasFiniteIrrationalityMeasure a`: `a` is irrational and such constants exist.

The lower bound alone already excludes rational `a` (take `p / q = a`); irrationality is kept in
the definition so that it reads as the condition is usually worded.
-/

namespace Real

/-- The real number `a` is irrational of finite irrationality measure: it is irrational and
there are constants `C > 0` and `μ > 0` such that `C * q ^ (-μ) ≤ |a - p / q|` for every integer
`p` and every natural number `q ≥ 1`. Every algebraic irrational number has this property and
no Liouville number has it.

See more: standard textbooks
Convention: irrationality is part of the notion, so rational numbers, whose irrationality measure is 1 by the usual convention, do not have it; the fractions `p / q` need not be reduced and every denominator `q ≥ 1` counts. -/
def HasFiniteIrrationalityMeasure (a : ℝ) : Prop :=
  Irrational a ∧
    ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → C * (q : ℝ) ^ (-μ) ≤ |a - p / q|

end Real
