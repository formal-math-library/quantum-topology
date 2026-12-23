/-
The distance between two slopes of a torus.
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.Basic

/-!
# Distance between slopes

A slope of a torus with a chosen basis `(m, l)` of its first homology is recorded by a pair
`(p, q)` of coprime integers, the class `p m + q l`, up to a common sign.  The distance of two
slopes is the absolute value of the intersection number of their classes.

## Main definition

* `Manifold3.slopeDistance r₁ r₂`: the distance `Δ(r₁, r₂)`.
-/

namespace Manifold3

/-- The **distance** `Δ(r₁, r₂)` of two slopes of a torus, given by their coordinates
`r₁ = (p, q)` and `r₂ = (r, s)` in a basis of the first homology of the torus: `|p s - q r|`, the
absolute value of the algebraic intersection number of the two classes.  For slopes, that is for
coprime pairs, it is also the least number of points in which curves of the two slopes meet.

See more: boyer-zhang-exceptional-surgery-knots p.1
Convention: a slope is a coprime pair (p, q) up to sign in any basis of the torus' homology; Δ is computed as the absolute algebraic intersection number, as the source allows on a torus; the formula is kept for pairs that are not coprime. -/
def slopeDistance (r₁ r₂ : ℤ × ℤ) : ℕ :=
  (r₁.1 * r₂.2 - r₁.2 * r₂.1).natAbs

end Manifold3
