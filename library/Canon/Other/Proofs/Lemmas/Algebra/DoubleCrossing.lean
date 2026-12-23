import Mathlib.Algebra.Group.Hom.Defs

/-!
# Double crossings

For a sequence of elements of a monoid, thought of as the exchanges of neighbouring strands, the
double crossing of the strand `m` round the strands before it is
`B (m - 1) ⋯ B 0 * B 0 ⋯ B (m - 1)`.

## Main definitions

* `Canon.doubleCrossing`: the product, by recursion on `m`.
-/

namespace Canon

variable {M : Type*} [Monoid M] (B : ℕ → M)

/-- The double crossing of the strand `m` round the strands before it. -/
def doubleCrossing : ℕ → M
  | 0 => 1
  | m + 1 => B m * doubleCrossing m * B m

@[simp]
theorem doubleCrossing_zero : doubleCrossing B 0 = 1 :=
  rfl

theorem doubleCrossing_succ (m : ℕ) :
    doubleCrossing B (m + 1) = B m * doubleCrossing B m * B m :=
  rfl

/-- A homomorphism carries double crossings to double crossings. -/
theorem map_doubleCrossing {N : Type*} [Monoid N] (φ : M →* N) {B' : ℕ → N} :
    ∀ m, (∀ i < m, B' i = φ (B i)) → doubleCrossing B' m = φ (doubleCrossing B m)
  | 0, _ => (map_one φ).symm
  | m + 1, h => by
    rw [doubleCrossing_succ, doubleCrossing_succ, map_mul, map_mul, h m (Nat.lt_succ_self m),
      map_doubleCrossing φ m fun i hi => h i (Nat.lt_succ_of_lt hi)]

end Canon
