import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairCube
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPush

/-!
# Exchanging two factors past the unit

The braid relation of two factors with the unit is invisible after the left unitor: it is the
layer of the unit in two slides past a pair.

## Main definitions

* `exchangePastUnits`: an exchange commutes with identity sides.

## Main results

* `isNatural_unitPrism`: the prism of two factors and the unit commutes.
* `swapUnitSquare_exchange`: the layer of the unit.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- An exchange commutes with identity sides. -/
abbrev exchangePastUnits (x y z : M) :
    swapHead x y z ≫ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ≫ 𝟙 (tensorObj y (tensorObj x z)) ≅
      (tensorHom (𝟙 x) (𝟙 (tensorObj y z)) ≫ 𝟙 (tensorObj x (tensorObj y z))) ≫
        swapHead x y z :=
  whiskerLeftIso _ (ρ_ _ ≪≫ tensorId y (tensorObj x z)) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso (ρ_ _ ≪≫ tensorId x (tensorObj y z)).symm _

/-- The exchange with the unit and the left unitor, behind a factor. -/
abbrev unitSlideCell (x y z : M) :
    tensorHom (𝟙 x) (swapHead y unit z) ≫ tensorHom (𝟙 x) (leftUnitor (tensorObj y z)).hom ≅
      tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom) :=
  compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl (𝟙 x)) (swapHeadLeftUnitor y z)

/-- Exchanging two factors commutes with exchanging both with the unit. -/
theorem isNatural_unitPrism (x y z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (braidFace x y unit z) (unitSecond x y z))
      (unitFirst x y z)
      (unitSlideCell x y z).hom (swapHeadLeftUnitor y (tensorObj x z)).hom := by
  have hL := (isCompatible_braidFace_hex x y unit z).comp (isCompatible_unitSecond_hex x y z)
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at hL
  have hR := isCompatible_unitFirst_hex x y z
  have hβ := (isNatural_braidingNat_comp x (swapHead y unit z)
      (leftUnitor (tensorObj y z)).hom).trans
    (isTransformation.braidingNat_natural (𝟙 (𝟙 x)) (swapHeadLeftUnitor y z).hom)
  have hC := BicatOver.IsOver.isNatural_comp (T :=
      (Iso.symm (chartUnitFirstOver y z x) :
        BicatSquare (chartTriple unit y z x) (associator y z x).hom _ _))
    (W := (Iso.symm (chartUnitSecondOver y z x) :
        BicatSquare (chartTriple y unit z x) (associator y z x).hom _ _))
    (isOver_chartTripleHead_unit y z x)
  rw [← swapHeadLeftUnitor_eq_swapUnitOver, ← swapHeadLeftUnitor_eq_swapUnitOver,
    tensorRight_eq] at hC
  have h : BicatSquare.IsNatural
      (BicatSquare.paste (BicatSquare.comp (braidFace x y unit z) (unitSecond x y z)) _)
      (BicatSquare.paste (unitFirst x y z) _)
      (unitSlideCell x y z).hom (swapHeadLeftUnitor y (tensorObj z x)).hom :=
    BicatSquare.IsNatural.congr hL.symm hR.symm (BicatSquare.IsNatural.paste hβ hC)
  have ht := (swapHeadLeftUnitor_natural (𝟙 y) (braiding x z)).isNatural_symm
  rw [BicatSquare.paste_symm, tensor_id_left_symm] at ht
  exact BicatSquare.IsNatural.of_paste_right
    (WeakInverse.tensorLeft y (braidingInverse x z)).unit.symm ht h

/-- The unit layer of two slides commutes with the exchange of the two factors. -/
theorem swapUnitSquare_exchange (x y z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom))
        (f := swapHead x y (tensorObj unit z)) (g := swapHead x y z)
        (swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom).symm
        (secondFirst y (swapUnitSquare x z) (swapUnitSquare y (tensorObj x z))))
      (BicatSquare.comp (secondFirst x (swapUnitSquare y z) (swapUnitSquare x (tensorObj y z)))
        (leftUnitorNat (swapHead x y z)))
      (swapHeadBraid x y unit z ≪≫ (α_ _ _ _).symm).hom
      (exchangePastUnits x y z).hom := by
  have e : unitSlideCell x y z =
      BicatSquare.tensor (BicatSquare.id (𝟙 x)) (swapUnitSquare y z) ≪≫
        whiskerLeftIso _ (tensorId x (tensorObj y z)) ≪≫ ρ_ _ := by
    ext
    have k := tensor_id_rightUnitor x (swapUnitSquare y z)
    refine Eq.trans ?_ k.symm
    simp [swapUnitSquare]
  have h := isNatural_unitPrism x y z
  rw [e] at h
  simp only [BicatSquare.IsNatural, unitFirst, unitSecond, braidFace, exchangePastUnits,
    secondFirst] at h ⊢
  rw [← tensor_id_left_symm] at h
  generalize swapHeadNat (𝟙 x) (𝟙 y) (leftUnitor z).hom = n at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 y)) (swapUnitSquare x z) = A at h ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 x)) (swapUnitSquare y z) = B' at h ⊢
  simp only [swapUnitSquare] at h ⊢
  generalize swapHeadLeftUnitor y (tensorObj x z) = c at h ⊢
  generalize swapHeadLeftUnitor x (tensorObj y z) = d at h ⊢
  generalize leftUnitorNat (swapHead x y z) = N at h ⊢
  generalize swapHeadBraid x y unit z = β at h ⊢
  generalize tensorId y (tensorObj x z) = I at h ⊢
  generalize tensorId x (tensorObj y z) = J at h ⊢
  let V := swapHead x y (tensorObj unit z) ≫ tensorHom (𝟙 y) (swapHead x unit z)
  have h' := congrArg Iso.inv (Iso.ext (α := whiskerRightIso _ (swapHead x y z) ≪≫ _)
    (β := _ ≪≫ whiskerLeftIso V c) h)
  dsimp [whiskerLeftIso, whiskerRightIso, V] at h' ⊢
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (c.hom ≫ c.inv) ⊗≫ β.hom ▷ (leftUnitor (tensorObj y (tensorObj x z))).hom ⊗≫
          (tensorHom (𝟙 x) (swapHead y unit z) ≫ swapHead x unit (tensorObj y z)) ◁ N.hom ⊗≫
          tensorHom (𝟙 x) (swapHead y unit z) ◁ d.hom ▷ swapHead x y z ⊗≫
          B'.hom ▷ swapHead x y z ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; dsimp only [V]; bicategory
    _ = 𝟙 _ ⊗≫ V ◁ c.hom ⊗≫ swapHead x y (tensorObj unit z) ◁ A.hom ⊗≫
          n.inv ▷ tensorHom (𝟙 y) (𝟙 (tensorObj x z)) ⊗≫
          tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom) ◁ swapHead x y z ◁ I.hom ⊗≫
          tensorHom (𝟙 x) (tensorHom (𝟙 y) (leftUnitor z).hom) ◁ J.inv ▷ swapHead x y z ⊗≫
          (B'.inv ≫ B'.hom) ▷ swapHead x y z ⊗≫ 𝟙 _ := by
      refine Eq.trans ?_ ((congrArg (fun t => 𝟙 _ ⊗≫ V ◁ c.hom ⊗≫ t ⊗≫
        B'.hom ▷ swapHead x y z ⊗≫ 𝟙 _) h'.symm).trans ?_)
      all_goals
        dsimp only [V]
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [V]; bicategory

end Canon.SymmetricMonoidalBicategoryData
