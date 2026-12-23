import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeComposites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ElbowPrism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Twice

/-!
# The layers of two slides put together

The three squares of a removed pair against an exchange behind it paste to the interchange.

## Main results

* `evHeadNat_eq`: the interchange of a removed pair in layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The square of the inverse bracketing of a pair against a 1-morphism behind it. -/
abbrev pairExchangeSquare (a b : M) {c c' : M} (h : c ⟶ c') :
    BicatSquare (associator a b c).inv (associator a b c').inv
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) h)) (tensorHom (𝟙 (tensorObj a b)) h) :=
  BicatSquare.changeSides (Iso.refl _) (tensorIso (tensorId a b) (Iso.refl h))
    (associatorInvNat (𝟙 a) (𝟙 b) h)

/-- The interchange of a removed pair is pasted from those of its three layers. -/
theorem evHeadNat_eq (e : tensorObj a b ⟶ unit) {c c' : M} (h : c ⟶ c') :
    evHeadNat e h =
      BicatSquare.paste (pairExchangeSquare a b h)
        (BicatSquare.paste (elbowExchangeSquare e h) (leftUnitorNat h)) := by
  have e₁ : elbowExchangeSquare e h =
      BicatSquare.changeSides (tensorIso (tensorId a b) (Iso.refl h)) (Iso.refl _)
        (BicatSquare.tensor
          (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm : BicatSquare e e _ (𝟙 unit))
          (BicatSquare.id h)) := by
    simp only [elbowExchangeSquare]
    rw [show BicatSquare.idSides e = BicatSquare.changeSides (tensorId a b) (Iso.refl _)
      (whiskerRightIso (tensorId a b) e ≪≫ λ_ e ≪≫ (ρ_ e).symm) by ext; simp]
    rw [← BicatSquare.changeSides_refl (BicatSquare.id h), BicatSquare.tensor_changeSides,
      BicatSquare.changeSides_refl (BicatSquare.id h)]
    congr 1
    ext; exact HomFunctor.tensorHom₂_id _ _
  rw [e₁]
  simp only [evHeadNat, pairExchangeSquare]
  conv_rhs => rw [← BicatSquare.changeSides_refl (leftUnitorNat h), BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]

end Canon.SymmetricMonoidalBicategoryData
