import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Defs

/-!
# Division rings of fractions

When an algebra embeds in a division ring whose elements are all fractions of it, the division
ring is its skew field of fractions. This is a property of the embedding.

## Main definitions

* `Canon.IsFractionDivisionRing`.
-/

namespace Canon

/-- The homomorphism `ι` makes `D` a division ring of fractions of `A`: it is injective and every
element of `D` is `(ι b)⁻¹ * ι a` with `ι b ≠ 0`.

-/
def IsFractionDivisionRing {R A D : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [DivisionRing D] [Algebra R D] (ι : A →ₐ[R] D) : Prop :=
  Function.Injective ι ∧ ∀ x : D, ∃ a b : A, ι b ≠ 0 ∧ x = (ι b)⁻¹ * ι a

end Canon
