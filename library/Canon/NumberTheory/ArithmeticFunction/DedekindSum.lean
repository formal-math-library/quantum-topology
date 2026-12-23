import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Floor

namespace Int

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-- The sawtooth function `((x))`: it is `x - ⌊x⌋ - 1/2` when `x` is not an integer, and `0`
when `x` is an integer. Written with Mathlib's fractional part, it is `Int.fract x - 1/2` off
the integers and `0` on them. It is odd, periodic with period `1`, and takes values in
`(-1/2, 1/2)`. It is defined over any linearly ordered field with a floor function.

Catalogue: nt-def-dedekind-sum. -/
def sawtooth (x : α) : α :=
  if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

end Int

/-- The Dedekind sum `s(h, k) = ∑_{r=1}^{k-1} ((r/k)) ((hr/k))`, with `((x))` the sawtooth
function `Int.sawtooth` (zero at integers). It is a rational number. The source's regime is
integers `h`, `k` with `k ≥ 1`. At `k = 0` the sum is empty and the value is `0`. The source's
sum over a full residue system `r mod k` has the same value, because the `r = 0` term vanishes.

See more: standard textbooks
Catalogue: nt-def-dedekind-sum. -/
def dedekindSum (h : ℤ) (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 k, Int.sawtooth ((r : ℚ) / k) * Int.sawtooth ((h * r : ℚ) / k)
