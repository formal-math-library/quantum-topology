/-
The residue of an integer modulo `N`.
-/
import Mathlib.Algebra.Order.Ring.Int

/-!
# The residue of an integer modulo `N`

`Int.residue N x` is the representative of the integer `x` modulo `N` among `0, 1, …, N - 1`.
-/

namespace Int

/-- The residue `res(x)` of the integer `x` modulo `N`: the element `r` of `{0, 1, …, N - 1}`
such that `N` divides `x - r`, as a natural number.

Convention: the source fixes `N ≥ 2`; the same formula is used for every natural number `N`, so that for `N = 1` the value is `0` and for `N = 0` it is `x` if `x ≥ 0` and `0` otherwise.

See more: murakami-murakami-colored-jones-volume p.10 -/
def residue (N : ℕ) (x : ℤ) : ℕ :=
  (x % (N : ℤ)).toNat

end Int
