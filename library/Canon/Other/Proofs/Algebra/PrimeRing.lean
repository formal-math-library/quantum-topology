import Mathlib.Algebra.Ring.Basic

/-!
# Prime rings

A noncommutative replacement for integral domains: `a R b = 0` forces `a = 0` or `b = 0`.
-/

namespace Canon

/-- A ring is *prime* if it is nonzero and, whenever `a * r * b = 0` for every `r`, one of `a`, `b`
vanishes.


-/
class IsPrimeRing (R : Type*) [Ring R] : Prop extends Nontrivial R where
  eq_zero_or_eq_zero_of_forall_mul_eq_zero : ∀ {a b : R}, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

end Canon
