import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Quadratic quasi-polynomial growth of a sequence of degrees

The degree of the coloured Jones polynomial of a knot is, for all large colours, a quadratic
quasi-polynomial in the colour.  This file has the part of that language that does not mention
knots: the eventual quasi-polynomial representation of a rational sequence, its set of slopes
(cluster points of four times the sequence over the square of the index) and its linear terms.
-/

namespace Canon

open Filter Topology

/-- The rational sequence `δ` is, for all sufficiently large `n`, the quadratic quasi-polynomial
`a n * n ^ 2 + b n * n + c n`, where the three coefficient functions are periodic with a common
positive integral period.



-/
structure IsEventuallyQuadraticQuasiPolynomial (δ a b c : ℕ → ℚ) : Prop where
  /-- The three coefficient functions have a common positive period. -/
  periodic : ∃ π, 0 < π ∧ Function.Periodic a π ∧ Function.Periodic b π ∧ Function.Periodic c π
  /-- The sequence agrees with the quasi-polynomial from some index on. -/
  eventually_eq : ∀ᶠ n in atTop, δ n = a n * (n : ℚ) ^ 2 + b n * (n : ℚ) + c n

/-- The set of real cluster points, as `n` tends to infinity, of the sequence `4 δ(n) / n²`.
For `δ` the highest (or lowest) degree of the coloured Jones polynomial these are the Jones
slopes.



-/
def degreeSlopes (δ : ℕ → ℚ) : Set ℝ :=
  {x | MapClusterPt x atTop fun n ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ)}

/-- The linear terms of the rational sequence `δ`: twice the values of the linear coefficient
`b` in a representation of `δ` as an eventual quadratic quasi-polynomial.  As `b` is periodic
these values are the cluster points of the sequence `2 b(n)`.



-/
def degreeLinearTerms (δ : ℕ → ℚ) : Set ℚ :=
  {x | ∃ a b c : ℕ → ℚ, IsEventuallyQuadraticQuasiPolynomial δ a b c ∧ ∃ n, 2 * b n = x}

end Canon
