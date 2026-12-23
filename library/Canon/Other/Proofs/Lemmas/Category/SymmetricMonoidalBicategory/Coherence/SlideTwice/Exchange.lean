import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Assembly

/-!
# Sliding an exchanged pair of outer layers past a removed pair

When the two outer layers of two slides commute with the exchange of the two factors, the slide of
their exchange past a removed pair is computed by sliding both.

## Main results

* `evHeadSlide_exchange`: the agreement, for given cells of the outer layers.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- Three composable 1-morphisms behind two factors. -/
abbrev comp₃TensorLeftTwice (x y : M) {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    tensorHom (𝟙 x) (tensorHom (𝟙 y) f) ≫ tensorHom (𝟙 x) (tensorHom (𝟙 y) g) ≫
        tensorHom (𝟙 x) (tensorHom (𝟙 y) h) ≅ tensorHom (𝟙 x) (tensorHom (𝟙 y) (f ≫ g ≫ h)) :=
  comp₃TensorLeft x _ _ _ ≪≫ tensorIso (Iso.refl _) (comp₃TensorLeft y f g h)

/-- The transposed squares of an exchange paste along composites of three. -/
theorem swapHeadNat_symm_paste₃ (x y : M) {p q r t : M} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) f))
        (swapHeadNat (𝟙 x) (𝟙 y) f).symm
        (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) g))
          (swapHeadNat (𝟙 x) (𝟙 y) g).symm (swapHeadNat (𝟙 x) (𝟙 y) h).symm))
      (swapHeadNat (𝟙 x) (𝟙 y) (f ≫ g ≫ h)).symm
      (comp₃TensorLeftTwice x y f g h) (comp₃TensorLeftTwice y x f g h) := by
  have e : ∀ (x y : M), comp₃TensorLeftTwice x y f g h =
      whiskerLeftIso _ (compTensorLeftTwice x y g h) ≪≫ compTensorLeftTwice x y f (g ≫ h) := by
    intro x y
    have hn := HomFunctor.compTensorLeft_natural_right x (tensorHom (𝟙 y) f)
      (compTensorLeft y g h).hom
    simp only [comp₃TensorLeftTwice, compTensorLeftTwice, comp₃TensorLeft]
    generalize compTensorLeft y g h = A at hn ⊢
    generalize compTensorLeft y f (g ≫ h) = B
    generalize compTensorLeft x (tensorHom (𝟙 y) f)
      (tensorHom (𝟙 y) g ≫ tensorHom (𝟙 y) h) = K at hn ⊢
    generalize compTensorLeft x (tensorHom (𝟙 y) g) (tensorHom (𝟙 y) h) = L
    generalize compTensorLeft x (tensorHom (𝟙 y) f) (tensorHom (𝟙 y) (g ≫ h)) = J at hn ⊢
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    have hs : (tensorIso (Iso.refl (𝟙 x)) (whiskerLeftIso (tensorHom (𝟙 y) f) A ≪≫ B)).hom =
        tensorHom₂ (𝟙 (𝟙 x)) (tensorHom (𝟙 y) f ◁ A.hom) ≫
          (tensorIso (Iso.refl (𝟙 x)) B).hom := by
      change tensorHom₂ _ _ = _ ≫ tensorHom₂ _ _
      rw [← HomFunctor.tensorHom₂_comp]; simp
    rw [hs, ← reassoc_of% hn]
    rfl
  rw [e, e]
  exact ((swapHeadNat_symm_paste x y g h).pasteLeft _).trans
    (swapHeadNat_symm_paste x y f (g ≫ h))

/-- Given the outer layers, two slides past a removed pair commute with the exchange. -/
theorem evHeadSlide_exchange (e : tensorObj a b ⟶ unit) (x y z : M)
    (θ : swapHead x y (tensorObj a (tensorObj b z)) ≫
        tensorHom (𝟙 y) (swapPair x a b z) ≫ swapPair y a b (tensorObj x z) ≅
      (tensorHom (𝟙 x) (swapPair y a b z) ≫ swapPair x a b (tensorObj y z)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 b) (swapHead x y z)))
    (hθ : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).inv))
        (f := swapHead x y (tensorObj a (tensorObj b z)))
        (g := swapHead x y (tensorObj (tensorObj a b) z))
        (swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).inv).symm
        (secondFirst y (swapPairSquare x a b z) (swapPairSquare y a b (tensorObj x z))))
      (BicatSquare.comp
        (secondFirst x (swapPairSquare y a b z) (swapPairSquare x a b (tensorObj y z)))
        (pairExchangeSquare a b (swapHead x y z)))
      θ.hom (swapHeadBraid x y (tensorObj a b) z ≪≫ (α_ _ _ _).symm).hom)
    (hu : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom))
        (f := swapHead x y (tensorObj unit z)) (g := swapHead x y z)
        (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom).symm
        (secondFirst y (swapUnitSquare x z) (swapUnitSquare y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (swapUnitSquare y z) (swapUnitSquare x (tensorObj y z)))
        (leftUnitorNat (swapHead x y z)))
      (swapHeadBraid x y unit z ≪≫ (α_ _ _ _).symm).hom
      (whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _).hom) :
    whiskerLeftIso _
        (α_ (tensorHom (𝟙 y) (swapPair x a b z)) (swapPair y a b (tensorObj x z)) (evHead e _) ≪≫
          whiskerLeftIso _ (α_ _ _ _ ≪≫ evHeadSlide e y (tensorObj x z)) ≪≫
          compTensorLeft y _ _ ≪≫ tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e x z)) ≪≫
        (swapHeadNat (𝟙 x) (𝟙 y) (evHead e z)).symm =
      (α_ _ _ _).symm ≪≫ whiskerRightIso θ _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (evHeadNat e (swapHead x y z)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso
          (α_ (tensorHom (𝟙 x) (swapPair y a b z)) (swapPair x a b (tensorObj y z))
              (evHead e _) ≪≫
            whiskerLeftIso _ (α_ _ _ _ ≪≫ evHeadSlide e x (tensorObj y z)) ≪≫
            compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e y z)) _ := by
  rw [evHeadSlide_comp_evHeadSlide, evHeadSlide_comp_evHeadSlide, evHeadNat_eq]
  have H := hθ.paste ((swapElbowSquare_exchange e x y z).paste hu)
  have N := swapHeadNat_symm_paste₃ x y (associator a b z).inv (tensorHom e (𝟙 z))
    (leftUnitor z).hom
  simp only [slideTwiceSquare]
  generalize secondFirst y (swapPairSquare x a b z) _ = A₂ at H ⊢
  generalize secondFirst x (swapPairSquare y a b z) _ = A₁ at H ⊢
  generalize secondFirst y (swapElbowSquare e x z) _ = B₂ at H ⊢
  generalize secondFirst x (swapElbowSquare e y z) _ = B₁ at H ⊢
  generalize secondFirst y (swapUnitSquare x z) _ = C₂ at H ⊢
  generalize secondFirst x (swapUnitSquare y z) _ = C₁ at H ⊢
  generalize pairExchangeSquare a b (swapHead x y z) = EA at H ⊢
  generalize elbowExchangeSquare e (swapHead x y z) = EE at H ⊢
  generalize leftUnitorNat (swapHead x y z) = EL at H ⊢
  generalize (swapHeadNat (𝟙 x) (𝟙 y) (associator a b z).inv).symm = nA at H N
  generalize (swapHeadNat (𝟙 x) (𝟙 y) (tensorHom e (𝟙 z))).symm = nE at H N
  generalize (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom).symm = nL at H N
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste,
    BicatSquare.comp_paste] at H
  simp only [BicatSquare.IsNatural] at H
  simp only [BicatSquare.IsCompatible, comp₃TensorLeftTwice] at N
  generalize (swapHeadNat (𝟙 x) (𝟙 y) (evHead e z)).symm = n at N ⊢
  generalize comp₃TensorLeft x _ _ _ ≪≫ tensorIso (Iso.refl (𝟙 x)) (comp₃TensorLeft y _ _ _) = c₁
    at N ⊢
  generalize comp₃TensorLeft y _ _ _ ≪≫ tensorIso (Iso.refl (𝟙 y)) (comp₃TensorLeft x _ _ _) = c₂
    at N ⊢
  generalize tensorId y (tensorObj x z) = i₂ at H ⊢
  generalize tensorId x (tensorObj y z) = i₁ at H ⊢
  generalize BicatSquare.paste nA _ = n₃ at H N
  generalize BicatSquare.paste EA _ = E at H ⊢
  generalize BicatSquare.paste A₂ _ = S₂ at H ⊢
  generalize BicatSquare.paste A₁ _ = S₁ at H ⊢
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at H N ⊢
  let U := tensorHom (𝟙 x) (tensorHom (𝟙 y) (associator a b z).inv) ≫
    tensorHom (𝟙 x) (tensorHom (𝟙 y) (tensorHom e (𝟙 z))) ≫
    tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom)
  let V := tensorHom (𝟙 y) (tensorHom (𝟙 x) (associator a b z).inv) ≫
    tensorHom (𝟙 y) (tensorHom (𝟙 x) (tensorHom e (𝟙 z))) ≫
    tensorHom (𝟙 y) (tensorHom (𝟙 x) (leftUnitor z).hom)
  symm
  calc
    _ = 𝟙 _ ⊗≫
          (θ.hom ▷ evHead e (tensorObj y (tensorObj x z)) ≫ (α_ _ _ _).hom ≫
            (tensorHom (𝟙 x) (swapPair y a b z) ≫ swapPair x a b (tensorObj y z)) ◁ E.hom ≫
            (α_ _ _ _).inv ≫ S₁.hom ▷ swapHead x y z ≫ (α_ _ _ _).hom) ⊗≫
          U ◁ i₁.hom ▷ swapHead x y z ⊗≫ c₁.hom ▷ swapHead x y z := by bicategory
    _ = 𝟙 _ ⊗≫ swapHead x y (tensorObj a (tensorObj b z)) ◁ S₂.hom ⊗≫
          (n₃.hom ▷ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ≫ (U ≫ swapHead x y z) ◁ i₂.hom) ⊗≫
          U ◁ (i₁.inv ≫ i₁.hom) ▷ swapHead x y z ⊗≫ c₁.hom ▷ swapHead x y z := by
      rw [H]; bicategory
    _ = 𝟙 _ ⊗≫ swapHead x y (tensorObj a (tensorObj b z)) ◁ S₂.hom ⊗≫
          (swapHead x y (tensorObj a (tensorObj b z)) ≫ V) ◁ i₂.hom ⊗≫
          (n₃.hom ≫ c₁.hom ▷ swapHead x y z) := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by rw [← N]; bicategory

end Canon.SymmetricMonoidalBicategoryData
