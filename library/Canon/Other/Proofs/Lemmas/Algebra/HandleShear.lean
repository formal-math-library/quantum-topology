import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# Products of two shears in each coordinate pair

On each pair of coordinates the shear of the first by `n` times the second, followed by the shear
of the second by `n` times the first.

## Main definitions

* `Canon.pairShear`: the map of one pair;
* `Canon.handleShear`: the map of a family of pairs, by twice a given number in each.
-/

namespace Canon

/-- The matrix `!![1 + n², n; n, 1]` on pairs of integers. -/
def pairShear (n : ℤ) : ℤ × ℤ →+ ℤ × ℤ where
  toFun v := ((1 + n ^ 2) * v.1 + n * v.2, n * v.1 + v.2)
  map_zero' := by simp
  map_add' v w := by ext <;> simp <;> ring

/-- The value on a pair. -/
@[simp]
theorem pairShear_apply (n : ℤ) (v : ℤ × ℤ) :
    pairShear n v = ((1 + n ^ 2) * v.1 + n * v.2, n * v.1 + v.2) :=
  rfl

/-- The pair shears by `2 * k j` in the `j`-th pair of coordinates. -/
def handleShear {ι : Type*} (k : ι → ℤ) : (ι → ℤ × ℤ) →+ (ι → ℤ × ℤ) where
  toFun v j := pairShear (2 * k j) (v j)
  map_zero' := funext fun j => map_zero _
  map_add' v w := funext fun j => map_add _ _ _

/-- The value in one pair. -/
@[simp]
theorem handleShear_apply {ι : Type*} (k : ι → ℤ) (v : ι → ℤ × ℤ) (j : ι) :
    handleShear k v j = pairShear (2 * k j) (v j) :=
  rfl

end Canon
