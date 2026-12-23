/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.Fibre.SwapKunneth

/-!
# Restricting closed images of external products

A closed image restricts along a monomorphism through which it factors to the closed image of the
restriction. Along an open immersion the inverse image of a module is its restriction, and so an
external product with the second factor a closed image is a closed image of the external product.

## Main results

* `SatakeTheory.nonempty_pull_push_iso_of_mono`
* `SatakeTheory.nonempty_holPull_single_iso`
* `SatakeTheory.nonempty_pushforward_externalProduct_right_iso`: `(1 × γ)_* (F ⊠ B) = F ⊠ γ_* B`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake

namespace SatakeTheory

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- The inverse image of a module along an open immersion of varieties is its restriction. -/
theorem nonempty_holPull_single_iso {X Y : SmoothVariety k} (j : X ⟶ Y)
    [IsOpenImmersion j.hom.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M) :
    Nonempty (((P.holPull j).obj
        ⟨_, haveI := Y.property.1; holonomicComplexes_single Y.obj hM⟩).obj ≅
      (singleFunctor _ 0).obj ((restrictDModules j.hom).obj M)) := by
  have := X.property.1
  have := Y.property.1
  have : IsOpenImmersion j.hom.left := ‹_›
  have : SmoothOfRelativeDimension 0 (toSchemeHom j) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 j.hom.left)
  obtain ⟨e⟩ := nonempty_shriekPullback_single_shift_iso j 0 M
  exact ⟨e ≪≫ (shiftFunctorZero _ ℤ).app _ ≪≫
    (singleFunctor _ 0).mapIso ((sheafTensorTransferIso j.hom).app M)⟩

omit [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The restriction of a holonomic module along an open immersion of varieties is holonomic. -/
theorem isHolonomicDModule_restrictDModules_hom {X Y : SmoothVariety k} (j : X ⟶ Y)
    [IsOpenImmersion j.hom.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((restrictDModules j.hom).obj M) := by
  have := X.property.1
  have := Y.property.1
  exact IsHolonomicDModule.prop_of_iso ((sheafTensorTransferIso j.hom).app M)
    (isHolonomicDModule_transferPullback j.hom hM)

variable [IsAlgClosed k] (I : HolonomicInputs P)

include I in
/-- **A closed image restricts along a monomorphism through which it factors.** -/
theorem nonempty_pull_push_iso_of_mono {T₁ T₀ Y W : SmoothVariety k} (t : T₁ ⟶ T₀)
    [IsIso (toSchemeHom t)] (c : T₁ ⟶ Y) (ι : T₀ ⟶ W) (w : Y ⟶ W) [Mono (toSchemeHom w)]
    (h : c ≫ w = t ≫ ι) (L : Hol.{w} T₀) :
    Nonempty ((P.holPull w).obj ((P.holPush ι).obj L) ≅
      (P.holPush c).obj ((P.holPull t).obj L)) := by
  obtain ⟨b⟩ := I.operations.baseChange t c ι w
    (IsPullback.of_horiz_isIso_mono ⟨(congrArg toSchemeHom h).symm⟩)
  exact ⟨b.app L⟩

variable {U B₀ B : SmoothVariety k}

/-- The identity of the first factor times a map of the second, of varieties. -/
def secondFactorMap (U : SmoothVariety k) (γ : B₀ ⟶ B) : prodVariety U B₀ ⟶ prodVariety U B :=
  ObjectProperty.homMk (prod.map (𝟙 U.obj) γ.hom)

/-- The exchange of two factors, of varieties. -/
def factorSwap (U B : SmoothVariety k) : prodVariety U B ⟶ prodVariety B U :=
  ObjectProperty.homMk (prod.braiding U.obj B.obj).hom

omit [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A closed immersion of the second factor is one of the product. -/
theorem isClosedImmersion_secondFactorMap (U : SmoothVariety k) (γ : B₀ ⟶ B)
    [IsClosedImmersion (toSchemeHom γ)] :
    IsClosedImmersion (secondFactorMap U γ).hom.left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    ((isPullback_prod_map_id U.obj γ.hom).map (Over.forget (Spec (CommRingCat.of k)))).flip
    ‹IsClosedImmersion (toSchemeHom γ)›

include I in
/-- **`(1 × γ)_* (F ⊠ M) = F ⊠ γ_* M`** for a closed immersion `γ` and holonomic modules. -/
theorem nonempty_pushforward_externalProduct_right_iso (γ : B₀ ⟶ B)
    [IsClosedImmersion (toSchemeHom γ)]
    {F : SheafOfModules.{u} (differentialOperatorSheaf U.obj)} (hF : IsHolonomicDModule F)
    {M : SheafOfModules.{u} (differentialOperatorSheaf B₀.obj)} (hM : IsHolonomicDModule M) :
    Nonempty ((pushforwardDModule (secondFactorMap U γ).hom).obj
        (((externalProduct U.obj B₀.obj).obj F).obj M) ≅
      ((externalProduct U.obj B.obj).obj F).obj ((pushforwardDModule γ.hom).obj M)) := by
  have := U.property.1
  have := B₀.property.1
  have := B.property.1
  have := isClosedImmersion_secondFactorMap U γ
  have := isClosedImmersion_prodVarietyMap γ U
  have : IsClosedImmersion (prodVarietyMap γ U).hom.left := this
  have : ∀ (A A' : SmoothVariety k), IsIso (toSchemeHom (factorSwap A A')) := fun A A' =>
    inferInstanceAs (IsIso ((Over.forget (Spec (CommRingCat.of k))).map
      (prod.braiding A.obj A'.obj).hom))
  have : ∀ (A A' : SmoothVariety k), IsOpenImmersion (factorSwap A A').hom.left := fun A A' =>
    haveI : IsIso (factorSwap A A').hom.left := this A A'
    inferInstance
  have hsq : secondFactorMap U γ ≫ factorSwap U B = factorSwap U B₀ ≫ prodVarietyMap γ U := by
    refine ObjectProperty.hom_ext _ ?_
    change prod.map (𝟙 U.obj) γ.hom ≫ (prod.braiding U.obj B.obj).hom =
      (prod.braiding U.obj B₀.obj).hom ≫ prod.map γ.hom (𝟙 U.obj)
    ext <;> simp
  -- the two external products on the exchanged sides
  have hMF : IsHolonomicDModule (((externalProduct B₀.obj U.obj).obj M).obj F) :=
    isHolonomicDModule_externalProduct (prodVariety B₀ U).property.1 hM hF
  have hγMF : IsHolonomicDModule
      (((externalProduct B.obj U.obj).obj ((pushforwardDModule γ.hom).obj M)).obj F) :=
    isHolonomicDModule_externalProduct (prodVariety B U).property.1
      (haveI : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
       isHolonomicDModule_pushforward γ hM) hF
  obtain ⟨x⟩ := nonempty_externalProduct_pushforward_iso I γ hM hF
  obtain ⟨b⟩ := nonempty_pull_push_iso_of_mono I (factorSwap U B₀) (secondFactorMap U γ)
    (prodVarietyMap γ U) (factorSwap U B) hsq
    (⟨_, holonomicComplexes_single _ hMF⟩ : Hol.{w} (prodVariety B₀ U))
  obtain ⟨s₁⟩ := nonempty_holPull_single_iso (P := P) (factorSwap U B) hγMF
  obtain ⟨s₂⟩ := nonempty_holPull_single_iso (P := P) (factorSwap U B₀) hMF
  obtain ⟨p₁⟩ := nonempty_directImage_singleObj_iso (prodVarietyMap γ U).hom
    (((externalProduct B₀.obj U.obj).obj M).obj F)
  obtain ⟨p₂⟩ := nonempty_directImage_singleObj_iso (secondFactorMap U γ).hom
    ((restrictDModules (factorSwap U B₀).hom).obj
      (((externalProduct B₀.obj U.obj).obj M).obj F))
  have e₁ := (singleFunctor _ 0).preimageIso (p₂.symm ≪≫
    (directImage (secondFactorMap U γ).hom).mapIso s₂.symm ≪≫
    ((holonomicComplexes _).ι.mapIso b).symm ≪≫
    (shriekPullback (factorSwap U B).hom).mapIso
      (p₁ ≪≫ (singleFunctor _ 0).mapIso x.symm) ≪≫ s₁)
  have r : ∀ (A A' : SmoothVariety k) [Smooth A.obj.hom] [Smooth A'.obj.hom]
      (N : SheafOfModules.{u} (differentialOperatorSheaf A.obj))
      (N' : SheafOfModules.{u} (differentialOperatorSheaf A'.obj)),
      (restrictDModules (factorSwap A A').hom).obj (((externalProduct A'.obj A.obj).obj N').obj N) ≅
        ((externalProduct A.obj A'.obj).obj N).obj N' := fun A A' _ _ N N' =>
    ((sheafTensorTransferIso (factorSwap A A').hom).app _).symm ≪≫
      ((externalProductSwapIso A.obj A'.obj).app N').app N
  exact ⟨(pushforwardDModule (secondFactorMap U γ).hom).mapIso (r U B₀ F M).symm ≪≫ e₁ ≪≫
    r U B F ((pushforwardDModule γ.hom).obj M)⟩

end SatakeTheory

end
