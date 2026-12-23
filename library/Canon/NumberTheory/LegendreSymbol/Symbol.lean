/-
The Legendre symbol of an integer with respect to a prime, by cases.
-/
import Mathlib.Data.Int.ModEq

/-!
# The Legendre symbol, by cases

`NumberTheory.legendreSymbol p a` is the integer `(a | p)` attached to an integer `a` and a
modulus `p`: it is `0` when `p` divides `a`, `1` when `p` does not divide `a` and `a` is a
quadratic residue modulo `p`, and `-1` otherwise.  The symbol is meant for odd primes `p`; the
same three cases are used for every natural number `p`, so that no hypothesis on `p` is carried
around.  The tests prove that it agrees with Mathlib's `legendreSym` at every prime.
-/

namespace NumberTheory

open Classical in
/-- The Legendre symbol `(a | p)` of the integer `a` with respect to `p`, by cases: it is `0` if
`p` divides `a`; otherwise it is `1` if `a` is congruent modulo `p` to the square of some
integer, and `-1` if it is not.  Here `p` stands for an odd prime; for any other natural number
`p` the value is given by the same three cases.

See more: shoup-computational-intro p.360
See more: stein-ent p.77; shoup-computational-intro p.360 ; stein-ent p.77 -/
noncomputable def legendreSymbol (p : ℕ) (a : ℤ) : ℤ :=
  if (p : ℤ) ∣ a then 0 else if ∃ b : ℤ, a ≡ b ^ 2 [ZMOD p] then 1 else -1

end NumberTheory
