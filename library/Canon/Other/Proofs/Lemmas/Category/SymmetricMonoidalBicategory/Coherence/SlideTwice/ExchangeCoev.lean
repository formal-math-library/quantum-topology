import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.SlideLayers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Exchange
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairHexagon

/-!
# Sliding an exchanged unit layer past an inserted pair

When the unit layer of two slides commutes with the exchange of the two factors, the slide of
their exchange past an inserted pair is computed by sliding both: the middle layer is the
naturality of the braid relation, the last one is the braid relation with the pair.

## Main definitions

* `coevHeadPass`: a factor passes an inserted pair.

## Main results

* `coevHeadPass_exchange`: two passages commute with the exchange of the two factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}
  (c : unit ⟶ tensorObj a b)

/-- A factor passes an inserted pair: the slide, read as a square. -/
abbrev coevHeadPass (x z : M) :
    BicatSquare (tensorHom (𝟙 x) (coevHead c z)) (coevHead c (tensorObj x z))
      (𝟙 (tensorObj x z)) (swapPair x a b z) :=
  (coevHeadSlide c x z ≪≫ (λ_ _).symm).symm

/-- The splitting of the exchange with a product, in its two forms. -/
theorem pairInsertSquare_eq (x a b z : M) :
    pairInsertSquare x a b z = swapPairForward x a b z := by
  ext
  dsimp [pairInsertSquare, swapPairForward, whiskerLeftIso, whiskerRightIso,
    bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- The passage of the 1-morphism of a pair is the transposed square of exchanges. -/
theorem coevPassSquare_symm (x z : M) :
    (coevPassSquare c x z).symm = swapElbowSquare c x z := by
  ext
  simp [coevPassSquare, swapElbowSquare, tensorIso]

/-- The interchange of an inserted pair is pasted from those of its three layers. -/
theorem coevHeadNat_eq_layers {z z' : M} (h : z ⟶ z') :
    coevHeadNat c h =
      BicatSquare.paste (leftUnitorNat h).mate
        (BicatSquare.paste (elbowExchangeSquare c h) (associatorNatThird a b h)) := by
  have e₁ : elbowExchangeSquare c h =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (tensorId a b) (Iso.refl h))
        (BicatSquare.tensor
          (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm :
            BicatSquare c c (𝟙 unit) (tensorHom (𝟙 a) (𝟙 b)))
          (BicatSquare.id h)) := by
    simp only [elbowExchangeSquare]
    rw [show BicatSquare.idSides c = BicatSquare.changeSides (Iso.refl _) (tensorId a b)
      (λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (tensorId a b).symm) by ext; simp]
    rw [← BicatSquare.changeSides_refl (BicatSquare.id h), BicatSquare.tensor_changeSides,
      BicatSquare.changeSides_refl (BicatSquare.id h)]
    congr 1
    ext; exact HomFunctor.tensorHom₂_id _ _
  rw [e₁, show (associatorNatThird a b h :
      BicatSquare (associator a b z).hom (associator a b z').hom _ _) = BicatSquare.changeSides
        (tensorIso (tensorId a b) (Iso.refl h)) (Iso.refl _) (associatorNat (𝟙 a) (𝟙 b) h) by
    ext; simp]
  simp only [coevHeadNat]
  conv_rhs => rw [← BicatSquare.changeSides_refl (leftUnitorNat h).mate,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]

/-- The three layers of a passage, transposed, are the passage. -/
theorem isCompatible_layers_coevHeadPass (x z : M) :
    IsCompatible
      (BicatSquare.paste (u := tensorHom (𝟙 x) (leftUnitor z).inv)
        (v := (leftUnitor (tensorObj x z)).inv) (unitInsertSquare x z).symm
        (BicatSquare.paste (u := tensorHom (𝟙 x) (tensorHom c (𝟙 z)))
          (v := tensorHom c (𝟙 (tensorObj x z))) (swapElbowSquare c x z)
          (swapPairForward x a b z).symm))
      (coevHeadPass c x z) (comp₃TensorLeft x _ _ _) (Iso.refl _) := by
  have e := coevHeadSlide_eq c x z
  simp only [slideLayers, pairInsertSquare_eq] at e
  simp only [coevHeadPass, e, ← coevPassSquare_symm]
  rw [← comp_symm, ← comp_symm]
  simp only [IsCompatible]
  generalize BicatSquare.comp (unitInsertSquare x z) _ = S
  generalize comp₃TensorLeft x (leftUnitor z).inv (tensorHom c (𝟙 z))
    (associator a b z).hom = γ
  simp

/-- The layers behind a factor. -/
theorem isCompatible_layers_coevHeadPass_tensor (y x z : M) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 y))
          ((unitInsertSquare x z).symm :
            BicatSquare (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv
              (𝟙 _) (swapHead x unit z)))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapElbowSquare c x z))
          (BicatSquare.tensor (BicatSquare.id (𝟙 y))
            ((swapPairForward x a b z).symm :
              BicatSquare (tensorHom (𝟙 x) (associator a b z).hom)
                (associator a b (tensorObj x z)).hom _ (swapPair x a b z)))))
      (BicatSquare.tensor (BicatSquare.id (𝟙 y)) (coevHeadPass c x z))
      (comp₃TensorLeftTwice y x _ _ _) (comp₃TensorLeft y _ _ _) := by
  have h := (isCompatible_comp₃TensorLeft (𝟙 y)
      ((unitInsertSquare x z).symm :
        BicatSquare (tensorHom (𝟙 x) (leftUnitor z).inv) (leftUnitor (tensorObj x z)).inv
          (𝟙 _) (swapHead x unit z))
      (swapElbowSquare c x z)
      ((swapPairForward x a b z).symm :
        BicatSquare (tensorHom (𝟙 x) (associator a b z).hom)
          (associator a b (tensorObj x z)).hom _ (swapPair x a b z))).trans
    ((isCompatible_refl (BicatSquare.id (𝟙 y))).tensor (isCompatible_layers_coevHeadPass c x z))
  convert h using 1
  rw [tensorIso_refl, Iso.trans_refl]

/-- Given the unit layer, two passages of an inserted pair commute with the exchange. -/
theorem coevHeadPass_exchange (x y z : M)
    (hu : BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).inv))
        (f := swapHead x y z) (g := swapHead x y (tensorObj unit z))
        (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).inv).symm
        (secondFirst y (h := tensorHom (𝟙 x) (leftUnitor z).inv)
          (k := (leftUnitor (tensorObj x z)).inv) (unitInsertSquare x z).symm
          (unitInsertSquare y (tensorObj x z)).symm))
      (BicatSquare.comp
        (secondFirst x (h := tensorHom (𝟙 y) (leftUnitor z).inv)
          (k := (leftUnitor (tensorObj y z)).inv) (unitInsertSquare y z).symm
          (unitInsertSquare x (tensorObj y z)).symm)
        (leftUnitorNat (swapHead x y z)).mate)
      (whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _).hom
      (swapHeadBraid x y unit z ≪≫ (α_ _ _ _).symm).hom) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (coevHead c z)))
        (f := swapHead x y z) (g := swapHead x y (tensorObj a (tensorObj b z)))
        (swapHeadNat (𝟙 x) (𝟙 y) (coevHead c z)).symm
        (secondFirst y (coevHeadPass c x z) (coevHeadPass c y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (coevHeadPass c y z) (coevHeadPass c x (tensorObj y z)))
        (coevHeadNat c (swapHead x y z)))
      (whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _).hom
      (pairBraid x y a b z).hom := by
  have H := hu.paste
    ((swapElbowSquare_exchange c x y z).paste (isNatural_pairBraid x y a b z))
  rw [comp_paste, comp_paste, comp_paste, comp_paste] at H
  simp only [secondFirst] at H ⊢
  rw [comp_paste, comp_paste, comp_paste, comp_paste, ← coevHeadNat_eq_layers] at H
  exact H.congr
    ((swapHeadNat_symm_paste₃ x y (leftUnitor z).inv (tensorHom c (𝟙 z))
      (associator a b z).hom).comp
      ((isCompatible_layers_coevHeadPass_tensor c y x z).comp
        (isCompatible_layers_coevHeadPass c y (tensorObj x z))))
    (((isCompatible_layers_coevHeadPass_tensor c x y z).comp
        (isCompatible_layers_coevHeadPass c x (tensorObj y z))).comp (isCompatible_refl _))

end Canon.SymmetricMonoidalBicategoryData
