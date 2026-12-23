import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# Preadditive categories up to sign

The projectivization of a preadditive category has the same objects, and a morphism of it is a
morphism of the category taken together with its negative.
-/

namespace Canon

open CategoryTheory

variable (C : Type*) [Category* C] [Preadditive C]

/-- Two morphisms are related when they are equal or negatives of one another.

-/
def signRel : HomRel C := fun _ _ f g => f = g ∨ f = -g

instance : Congruence (signRel C) where
  equivalence :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro f g (h | h)
        exacts [Or.inl h.symm, Or.inr (by rw [h, neg_neg])]
      trans := by
        rintro f g h (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg _)] }
  comp_left f := by
    rintro g g' (h | h)
    exacts [Or.inl (h ▸ rfl), Or.inr (by rw [h, Preadditive.comp_neg])]
  comp_right g := by
    rintro (h | h)
    exacts [Or.inl (h ▸ rfl), Or.inr (by rw [h, Preadditive.neg_comp])]

/-- The projectivization of a preadditive category: the same objects, every morphism identified
with its negative.

-/
abbrev UpToSign : Type _ := CategoryTheory.Quotient (signRel C)

namespace UpToSign

/-- The functor to the projectivization, which forgets the sign of a morphism.

-/
abbrev quotient : C ⥤ UpToSign C := CategoryTheory.Quotient.functor (signRel C)

end UpToSign

end Canon
