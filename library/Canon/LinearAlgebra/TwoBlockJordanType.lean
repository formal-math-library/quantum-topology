/-
Endomorphisms of Jordan type (m, m).
-/
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Endomorphisms of Jordan type `(m, m)`

An endomorphism of a vector space has Jordan type `(m, m)` if it is nilpotent and its Jordan
normal form has exactly two blocks, both of size `m`.

## Main definitions

* `Module.End.HasTwoBlockJordanType f m`: `f` has Jordan type `(m, m)`.
-/

namespace Module.End

/-- The endomorphism `f` has **Jordan type `(m, m)`**: in some basis `b (i, j)`, with `i < 2` and
`j < m`, it sends the first vector `b (i, 0)` of each of the two chains to `0` and each later vector
`b (i, j + 1)` to the one before it.

See more: cautis-kamnitzer-knot-homology-derived p.4
Convention: chain vectors are counted from zero, and for `m = 0` the space is zero. -/
def HasTwoBlockJordanType {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (m : ℕ) : Prop :=
  ∃ b : Module.Basis (Fin 2 × Fin m) K V,
    (∀ (i : Fin 2) (j : Fin m), (j : ℕ) = 0 → f (b (i, j)) = 0) ∧
      ∀ (i : Fin 2) (j j' : Fin m), (j' : ℕ) = (j : ℕ) + 1 → f (b (i, j')) = b (i, j)

end Module.End
