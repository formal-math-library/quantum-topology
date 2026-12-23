import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Negligible
import Canon.Other.Proofs.Lemmas.Category.QuotientMonoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TensorIdeal
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The Temperley–Lieb category modulo negligible morphisms

The negligible morphisms form a tensor ideal, so the quotient by them is again a linear monoidal
category with the natural numbers as objects, and the projection is a monoidal functor.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory MonoidalCategory

namespace TL

variable {R : Type u} [CommRing R] (δ : R)

/-- Two parallel morphisms are identified when their difference is negligible. -/
def negligibleRel : HomRel (TLCat δ) := fun _ _ f g => TL.IsNegligible (f - g)

instance : Congruence (negligibleRel δ) where
  equivalence :=
    { refl := fun f => by rw [negligibleRel, sub_self]; exact .zero
      symm := fun {f g} h => show TL.IsNegligible _ from neg_sub f g ▸ IsNegligible.neg h
      trans := fun {f g h} hfg hgh => by
        rw [negligibleRel, ← sub_add_sub_cancel f g h]
        exact hfg.add hgh }
  comp_left := fun {X Y Z} a {g g'} h =>
    show TL.IsNegligible (δ := δ) (a ≫ g - a ≫ g') from
      Preadditive.comp_sub a g g' ▸ IsNegligible.comp_left a h
  comp_right := fun {X Y Z} {g g'} b h =>
    show TL.IsNegligible (δ := δ) (g ≫ b - g' ≫ b) from
      Preadditive.sub_comp g g' b ▸ IsNegligible.comp_right h b

/-- Congruent morphisms have congruent sums. -/
theorem negligibleRel_add ⦃X Y : TLCat δ⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (hf : negligibleRel δ f₁ f₂)
    (hg : negligibleRel δ g₁ g₂) : negligibleRel δ (f₁ + g₁) (f₂ + g₂) := by
  rw [negligibleRel, add_sub_add_comm]
  exact hf.add hg

/-- Congruent morphisms have congruent multiples. -/
theorem negligibleRel_smul (a : R) ⦃X Y : TLCat δ⦄ (f₁ f₂ : X ⟶ Y)
    (hf : negligibleRel δ f₁ f₂) : negligibleRel δ (a • f₁) (a • f₂) := by
  rw [negligibleRel, ← smul_sub]
  exact hf.smul a

/-- Congruent morphisms stay congruent with strands added on their left. -/
theorem negligibleRel_whiskerLeft (X : TLCat δ) {Y Z : TLCat δ} (f g : Y ⟶ Z)
    (h : negligibleRel δ f g) : negligibleRel δ (X ◁ f) (X ◁ g) := by
  show TL.IsNegligible (tensorHom δ (𝟙 _) f - tensorHom δ (𝟙 _) g)
  rw [← tensorHom_sub]
  exact isTensorIdeal_negligible.tensor_left _ h

/-- Congruent morphisms stay congruent with strands added on their right. -/
theorem negligibleRel_whiskerRight {Y Z : TLCat δ} (f g : Y ⟶ Z) (X : TLCat δ)
    (h : negligibleRel δ f g) : negligibleRel δ (f ▷ X) (g ▷ X) := by
  show TL.IsNegligible (tensorHom δ f (𝟙 _) - tensorHom δ g (𝟙 _))
  rw [← sub_tensorHom]
  exact isTensorIdeal_negligible.tensor_right _ h

/-- The quotient of the Temperley–Lieb category by its negligible morphisms: the same objects,
with morphisms taken modulo negligible ones.


-/
def NegligibleQuotient : Type :=
  CategoryTheory.Quotient (negligibleRel δ)

instance : Category (NegligibleQuotient δ) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (negligibleRel δ)))

instance : Preadditive (NegligibleQuotient δ) :=
  CategoryTheory.Quotient.preadditive (negligibleRel δ) (negligibleRel_add δ)

/-- The tensor product of the quotient by negligible morphisms: that of the Temperley–Lieb
category, juxtaposition, on objects and on classes of morphisms.


-/
instance NegligibleQuotient.monoidal : MonoidalCategory (NegligibleQuotient δ) :=
  quotientMonoidal (negligibleRel δ) (negligibleRel_whiskerLeft δ) (negligibleRel_whiskerRight δ)

/-- The projection of the Temperley–Lieb category onto its quotient by negligible morphisms.


-/
def negligibleFunctor : TLCat δ ⥤ NegligibleQuotient δ :=
  CategoryTheory.Quotient.functor (negligibleRel δ)

/-- The projection onto the quotient by negligible morphisms is a monoidal functor, with
identities as structure maps.


-/
instance negligibleFunctorMonoidal : (negligibleFunctor δ).Monoidal :=
  quotientFunctorMonoidal (negligibleRel δ) (negligibleRel_whiskerLeft δ)
    (negligibleRel_whiskerRight δ)

instance : (negligibleFunctor δ).Additive :=
  CategoryTheory.Quotient.functor_additive (negligibleRel δ) (negligibleRel_add δ)

instance : (negligibleFunctor δ).Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor (negligibleRel δ)).Full

instance : Linear R (NegligibleQuotient δ) :=
  letI := CategoryTheory.Quotient.preadditive (negligibleRel δ) (negligibleRel_add δ)
  haveI := CategoryTheory.Quotient.functor_additive (negligibleRel δ) (negligibleRel_add δ)
  CategoryTheory.Quotient.linear R (negligibleRel δ) (negligibleRel_smul δ)

instance : (negligibleFunctor δ).Linear R where
  map_smul _ _ := rfl

end TL

end Canon
