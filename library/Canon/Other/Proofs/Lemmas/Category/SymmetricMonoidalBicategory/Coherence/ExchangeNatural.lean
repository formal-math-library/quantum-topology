import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Exchange

/-!
# Naturality of the exchange

The square of the exchange of neighbouring factors is natural in 2-cells and respects composites
and identities, as the squares of the associator and the braiding do.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a a' a'' b b' b'' c c' c'' : M}

/-- The square of the inverse associator is natural in 2-cells. -/
theorem associatorInvNat_natural {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (η : f ⟶ f₁)
    (θ : g ⟶ g₁) (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (associatorInvNat f g h) (associatorInvNat f₁ g₁ h₁)
      (tensorHom₂ η (tensorHom₂ θ ζ)) (tensorHom₂ (tensorHom₂ η θ) ζ) :=
  BicatSquare.mate_natural _ _ _ _ (isTransformation.associatorNat_natural η θ ζ)

/-- The square of the exchange is natural in 2-cells. -/
theorem swapHeadNat_natural {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} {h h₁ : c ⟶ c'} (η : f ⟶ f₁)
    (θ : g ⟶ g₁) (ζ : h ⟶ h₁) :
    BicatSquare.IsNatural (swapHeadNat f g h) (swapHeadNat f₁ g₁ h₁)
      (tensorHom₂ η (tensorHom₂ θ ζ)) (tensorHom₂ θ (tensorHom₂ η ζ)) := by
  have hb : BicatSquare.IsNatural (braidingNat f g) (braidingNat f₁ g₁) (tensorHom₂ η θ)
      (tensorHom₂ θ η) := isTransformation.braidingNat_natural η θ
  have ha : BicatSquare.IsNatural (associatorNat g f h) (associatorNat g₁ f₁ h₁)
      (tensorHom₂ (tensorHom₂ θ η) ζ) (tensorHom₂ θ (tensorHom₂ η ζ)) :=
    isTransformation.associatorNat_natural θ η ζ
  exact (associatorInvNat_natural η θ ζ).paste
    ((hb.tensor (BicatSquare.isNatural_id ζ)).paste ha)

/-- The square of the exchange at composites is the composite of the squares. -/
theorem swapHeadNat_comp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') (h : c ⟶ c')
    (h' : c' ⟶ c'') :
    swapHeadNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp g h g' h'))
        (tensorComp g (tensorHom f h) g' (tensorHom f' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp f h f' h'))
        ((swapHeadNat f g h).comp (swapHeadNat f' g' h')) := by
  have hT := isTransformation (B := M)
  have e₁ : associatorInvNat (f ≫ f') (g ≫ g') (h ≫ h') =
      BicatSquare.changeSides
        (tensorComp f (tensorHom g h) f' (tensorHom g' h') ≪≫
          tensorIso (Iso.refl _) (tensorComp g h g' h'))
        (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (Iso.refl _))
        ((associatorInvNat f g h).comp (associatorInvNat f' g' h')) := by
    simp only [associatorInvNat]
    rw [hT.associatorNat_comp' f f' g g' h h', BicatSquare.mate_changeSides,
      BicatSquare.mate_comp]
  have e₂ : BicatSquare.tensor (braidingNat (f ≫ f') (g ≫ g')) (BicatSquare.id (h ≫ h')) =
      BicatSquare.changeSides
        (tensorComp (tensorHom f g) h (tensorHom f' g') h' ≪≫
          tensorIso (tensorComp f g f' g') (Iso.refl _))
        (tensorComp (tensorHom g f) h (tensorHom g' f') h' ≪≫
          tensorIso (tensorComp g f g' f') (Iso.refl _))
        ((BicatSquare.tensor (braidingNat f g) (BicatSquare.id h)).comp
          (BicatSquare.tensor (braidingNat f' g') (BicatSquare.id h'))) := by
    rw [hT.braidingNat_comp' f f' g g', ← BicatSquare.id_comp h h',
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id h) (BicatSquare.id h')),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [swapHeadNat]
  rw [e₁, e₂, hT.associatorNat_comp' g g' f f' h h', BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.comp_paste, BicatSquare.comp_paste]

/-- The square of the exchange at identities is the square of identities. -/
theorem swapHeadNat_id (a b c : M) :
    swapHeadNat (𝟙 a) (𝟙 b) (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
        (tensorIso (Iso.refl _) (tensorId a c) ≪≫ tensorId b (tensorObj a c)).symm
        (BicatSquare.idSides (swapHead a b c)) := by
  have hT := isTransformation (B := M)
  have e₁ : associatorInvNat (𝟙 a) (𝟙 b) (𝟙 c) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId b c) ≪≫ tensorId a (tensorObj b c)).symm
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
        (BicatSquare.idSides (associator a b c).inv) := by
    simp only [associatorInvNat]
    rw [hT.associatorNat_id' a b c, BicatSquare.mate_changeSides, BicatSquare.mate_idSides]
  have e₂ : BicatSquare.tensor (braidingNat (𝟙 a) (𝟙 b)) (BicatSquare.id (𝟙 c)) =
      BicatSquare.changeSides
        (tensorIso (tensorId a b) (Iso.refl _) ≪≫ tensorId (tensorObj a b) c).symm
        (tensorIso (tensorId b a) (Iso.refl _) ≪≫ tensorId (tensorObj b a) c).symm
        (BicatSquare.idSides (tensorHom (braiding a b) (𝟙 c))) := by
    rw [hT.braidingNat_id' a b, BicatSquare.id_id c,
      ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 c)), BicatSquare.tensor_changeSides,
      BicatSquare.tensor_idSides, BicatSquare.changeSides_changeSides]
    rfl
  simp only [swapHeadNat]
  rw [e₁, e₂, hT.associatorNat_id' b a c, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_idSides]

end Canon.SymmetricMonoidalBicategoryData
