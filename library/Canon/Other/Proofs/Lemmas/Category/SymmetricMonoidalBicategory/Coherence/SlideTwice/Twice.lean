import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Squares

/-!
# Two factors slide past an elbow layer by layer

The slides of two factors past a removed pair, one after the other, are the pasting of the three
layers, each taken for both factors.

## Main results

* `evHeadSlide_comp_evHeadSlide`: two slides are three layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The three layers of the slides of `x`, then `y`, past a removed pair. -/
abbrev slideTwiceSquare (e : tensorObj a b ⟶ unit) (y x z : M) :=
  BicatSquare.paste (secondFirst y (swapPairSquare x a b z) (swapPairSquare y a b (tensorObj x z)))
    (BicatSquare.paste
      (secondFirst y (swapElbowSquare e x z) (swapElbowSquare e y (tensorObj x z)))
      (secondFirst y (swapUnitSquare x z) (swapUnitSquare y (tensorObj x z))))

/-- Two slides past a removed pair are the three layers taken for both factors. -/
theorem evHeadSlide_comp_evHeadSlide (e : tensorObj a b ⟶ unit) (y x z : M) :
    α_ (tensorHom (𝟙 y) (swapPair x a b z)) (swapPair y a b (tensorObj x z)) (evHead e _) ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ evHeadSlide e y (tensorObj x z)) ≪≫
        compTensorLeft y _ _ ≪≫ tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e x z) =
      slideTwiceSquare e y x z ≪≫
        whiskerLeftIso _ (whiskerRightIso (tensorId y (tensorObj x z)) _ ≪≫ λ_ _) ≪≫ ρ_ _ ≪≫
        comp₃TensorLeft y _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft x _ _ _) := by
  have K := isCompatible_comp₃TensorLeft (𝟙 y) (swapPairSquare x a b z) (swapElbowSquare e x z)
    (swapUnitSquare x z)
  have L := tensor_id_rightUnitor y (BicatSquare.paste (swapPairSquare x a b z)
    (BicatSquare.paste (swapElbowSquare e x z) (swapUnitSquare x z)))
  simp only [evHeadSlide_eq, slideTwiceSquare, secondFirst]
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste]
  simp only [BicatSquare.IsCompatible] at K
  generalize hA : BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 y))
    (swapPairSquare x a b z)) _ = A at K ⊢
  generalize hP : BicatSquare.paste (swapPairSquare x a b z) _ = P at K L ⊢
  generalize hQ : BicatSquare.paste (swapPairSquare y a b (tensorObj x z)) _ = Q
  have e₁ : α_ _ _ _ ≪≫ ((α_ _ _ _).symm ≪≫ P ≪≫ ρ_ _ ≪≫
      comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom) =
      P ≪≫ ρ_ _ ≪≫ comp₃TensorLeft x _ _ _ := by ext; simp
  rw [e₁]
  ext
  generalize comp₃TensorLeft x (associator a b z).inv (tensorHom e (𝟙 z)) (leftUnitor z).hom = γ
  generalize compTensorLeft y (swapPair x a b z) _ = ε at L ⊢
  generalize comp₃TensorLeft y (associator a b (tensorObj x z)).inv
    (tensorHom e (𝟙 (tensorObj x z))) (leftUnitor (tensorObj x z)).hom = κ at K ⊢
  generalize comp₃TensorLeft y (tensorHom (𝟙 x) (associator a b z).inv) _ _ = κ' at K ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 y)) P = R at K L ⊢
  have h : (tensorIso (Iso.refl (𝟙 y)) (P ≪≫ ρ_ _ ≪≫ γ)).hom =
      tensorHom₂ (𝟙 (𝟙 y)) (P.hom ≫ (ρ_ _).hom) ≫ tensorHom₂ (𝟙 (𝟙 y)) γ.hom := by
    rw [← HomFunctor.tensorHom₂_comp]; simp
  simp only [Iso.trans_hom, whiskerLeftIso_hom, h, ← reassoc_of% L]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 y) (swapPair x a b z) ◁ Q.hom ⊗≫
          (tensorHom (𝟙 y) (swapPair x a b z) ◁ κ.hom ≫ R.hom) ⊗≫
          tensorHom (𝟙 y) (tensorHom (𝟙 x) (associator a b z).inv ≫
              tensorHom (𝟙 x) (tensorHom e (𝟙 z)) ≫ tensorHom (𝟙 x) (leftUnitor z).hom) ◁
            (tensorId y (tensorObj x z)).hom ⊗≫
          tensorHom₂ (𝟙 (𝟙 y)) γ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 y) (swapPair x a b z) ◁ Q.hom ⊗≫ A.hom ⊗≫
          (κ'.hom ▷ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ≫
            tensorHom (𝟙 y) (tensorHom (𝟙 x) (associator a b z).inv ≫
                tensorHom (𝟙 x) (tensorHom e (𝟙 z)) ≫ tensorHom (𝟙 x) (leftUnitor z).hom) ◁
              (tensorId y (tensorObj x z)).hom) ⊗≫
          tensorHom₂ (𝟙 (𝟙 y)) γ.hom := by rw [K]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Canon.SymmetricMonoidalBicategoryData
