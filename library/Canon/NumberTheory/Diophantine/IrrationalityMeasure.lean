import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic

namespace Real

/-- The *irrationality measure* (irrationality exponent) `μ(ξ)` of a real number `ξ`: the
supremum, in `EReal`, of the real numbers `μ` such that the inequality `|ξ - p/q| < q^{-μ}` has
infinitely many rational solutions `p/q`, each solution being a rational number `r` written in
lowest terms, so that `q = r.den`.

On irrational `ξ` the value lies in `[2, ∞]` (Dirichlet's approximation theorem), it is `∞`
exactly for the Liouville numbers, and by Roth's theorem it is `2` for algebraic irrationals. On
rational `ξ` the value is `1`: only finitely many rationals approximate a rational to an order
greater than one. The supremum is never over the empty set: every `μ ≤ 0` is admissible.

See more: Bugeaud, Laurent, Combinatorial structure of Sturmian words and continued fraction
expansions of Sturmian numbers, arXiv:2104.09239, Definition 1.1.
Catalogue: nt-def-irrationality-measure. -/
noncomputable def irrationalityExponent (ξ : ℝ) : EReal :=
  ⨆ (μ : ℝ) (_ : {r : ℚ | |ξ - r| < (r.den : ℝ) ^ (-μ)}.Infinite), (μ : EReal)

end Real
