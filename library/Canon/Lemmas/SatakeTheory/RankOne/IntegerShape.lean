import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Int

/-!
# Cancellation of integers as one constant

The shape of a cochain complex indexed by the integers holds a proof that addition of integers can
be cancelled. Definitions replace such a proof by a constant of their own, statements do not; with
one constant as local instance the types in both are the same, which keeps proofs about cochain
complexes quick to check.

## Main definitions

* `SatakeTheory.RankOne.integerSemigroup`
-/

namespace SatakeTheory.RankOne

/-- The integers with addition as a semigroup with cancellation. -/
abbrev integerSemigroup : AddRightCancelSemigroup ℤ :=
  inferInstance

/-- Addition of integers can be cancelled. -/
theorem integerCancel : IsRightCancelAdd ℤ :=
  inferInstance

end SatakeTheory.RankOne
