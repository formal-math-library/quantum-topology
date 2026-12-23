/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.DerivedSystems

/-!
# Crystals as values of D-modules on smooth schemes

The equivalences of the derived categories of D-modules on smooth separated schemes of finite type
with the crystals on them, compatible with inverse images and external products, give a system of
values of the quasi-coherent D-modules on all smooth schemes.

## Main definitions and results

* `SatakeTheory.smoothDerivedSystem`: the system of equivalences.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake LanglandsSpectral
  HomologicalComplex MonoidalCategory Abelian SSet
open ClassicalLanglands hiding schemePrestack
open ComplexShape (up)
open DerivedGeometry.Prestack (schemeDeRham QCoh underlyingPullback)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory

section Modules

variable {k : Type u} [Field k] [CharZero k]

/-- The quasi-coherent D-modules on a smooth scheme. -/
def qcModules (P : SmoothSpace k) : ObjectProperty P.Modules :=
  isQuasicoherentDModule P.toOver

variable {P Q : SmoothSpace k}

instance abelian_qcModules : Abelian (qcModules P).FullSubcategory :=
  inferInstanceAs (Abelian (DModule P.toOver))

/-- Inverse images of quasi-coherent D-modules. -/
theorem qcModules_pull (f : P ⟶ Q) (A : Q.Modules) (hA : qcModules Q A) :
    qcModules P (((smoothPullbackSystem k).pull f).obj A) :=
  isQuasicoherent_transferPullback f.map A hA

/-- External products of quasi-coherent D-modules. -/
theorem qcModules_ext (A : P.Modules) (B : Q.Modules) (hA : qcModules P A) (hB : qcModules Q B) :
    qcModules _ ((((smoothExternalSystem k).ext P Q).obj A).obj B) :=
  isQuasicoherentDModule_externalProduct P.toOver Q.toOver hA hB

/-- Products of smooth separated schemes of finite type. -/
theorem smoothSeparatedFiniteType_tensor (hP : smoothSeparatedFiniteType k P.toOver)
    (hQ : smoothSeparatedFiniteType k Q.toOver) :
    smoothSeparatedFiniteType k (((smoothExternalSystem k).tensor.obj P).obj Q).toOver :=
  (smoothProd ⟨P.toOver, hP⟩ ⟨Q.toOver, hQ⟩).property

variable (P Q)

omit [CharZero k] in
/-- The projections of products of smooth schemes are smooth. -/
theorem smooth_projections :
    Smooth (prod.fst : P.toOver ⨯ Q.toOver ⟶ P.toOver).left ∧
      Smooth (prod.snd : P.toOver ⨯ Q.toOver ⟶ Q.toOver).left := by
  rw [← Over.prodLeftIsoPullback_hom_fst, ← Over.prodLeftIsoPullback_hom_snd]
  exact ⟨inferInstance, inferInstance⟩

/-- The first projection of a product of smooth schemes. -/
def smoothFst : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ P :=
  ⟨prod.fst, (smooth_projections P Q).1⟩

/-- The second projection of a product of smooth schemes. -/
def smoothSnd : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ Q :=
  ⟨prod.snd, (smooth_projections P Q).2⟩

variable {P Q}

/-- First projections of products of maps. -/
theorem tmap_smoothFst {U W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (smoothExternalSystem k).tmap f g ≫ smoothFst U W = smoothFst P Q ≫ f :=
  SmoothSpace.hom_ext (SmoothSpace.tensorMap_fst f g).symm

/-- Second projections of products of maps. -/
theorem tmap_smoothSnd {U W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    (smoothExternalSystem k).tmap f g ≫ smoothSnd U W = smoothSnd P Q ≫ g :=
  SmoothSpace.hom_ext (SmoothSpace.tensorMap_snd f g).symm

omit [CharZero k] in
/-- Vanishing of classes on equal schemes. -/
theorem subsingleton_ext_of_eq {X : Over (Spec (CommRingCat.of k))} (e : X = P.toOver)
    [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))] [HasExt.{u} P.Modules]
    {A K : SheafOfModules.{u} (differentialOperatorSheaf X)} {A' K' : P.Modules} (hA : HEq A A')
    (hK : HEq K K') {q : ℕ} (h : Subsingleton (Ext A K q)) : Subsingleton (Ext A' K' q) := by
  subst e
  cases hA
  cases hK
  exact h

/-- There are enough injective quasi-coherent D-modules. -/
theorem enoughInjectives_qcModules (hP : smoothSeparatedFiniteType k P.toOver) :
    EnoughInjectives (qcModules P).FullSubcategory := by
  have : IsNoetherian P.toOver.left := SmoothCrystals.isNoetherian_of_smoothSeparatedFiniteType hP
  exact (inferInstance : EnoughInjectives (DModule P.toOver))

end Modules

attribute [local instance 0] Preadditive.fullSubcategory
  ObjectProperty.instHasZeroMorphismsFullSubcategory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]

section Derived

variable {P Q : SmoothSpace k}

instance additive_ι_qcModules : (qcModules P).ι.Additive :=
  Functor.fullSubcategoryInclusion_additive (isQuasicoherentDModule P.toOver)

instance preservesFiniteLimits_ι_qcModules : PreservesFiniteLimits (qcModules P).ι :=
  preservesFiniteLimits_ι_isQuasicoherentDModule (X := P.toOver)

instance preservesFiniteColimits_ι_qcModules : PreservesFiniteColimits (qcModules P).ι :=
  preservesFiniteColimits_ι_isQuasicoherentDModule (X := P.toOver)

/-- The classes between quasi-coherent D-modules are those in their category. -/
theorem hasSameClasses_qcModules (hP : smoothSeparatedFiniteType k P.toOver) :
    HasSameClasses.{u, w} (qcModules P) := by
  have := enoughInjectives_qcModules hP
  obtain ⟨_, _, _⟩ := hP
  have h (X I : DModule P.toOver) (hI : Injective I) (m : ℕ) :=
    subsingleton_ext_of_eq (P := P) rfl .rfl .rfl
      (subsingleton_ext_of_injective_dModule (X := P.toOver) X I m)
  exact ⟨fun X Y n => (qcModules P).ι.mapExtAddHom_bijective_of_injective X (h X) Y n⟩

/-- External products of quasi-coherent D-modules. -/
theorem restrictBifunctor_qcModules (P Q : SmoothSpace k) :
    restrictBifunctor (qcModules P) (qcModules Q) qcModules_ext =
      externalDModuleFunctor P.toOver Q.toOver :=
  rfl

variable [h : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}

/-- **Crystals of external products of complexes are products of pullbacks of crystals.** -/
theorem KeepsExternalProducts.hasProductValues (hext : KeepsExternalProducts E)
    (X Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasProductValues (smoothExternalDModule X Y) (E X ⋙ toSheafColours _) (E Y ⋙ toSheafColours _)
      (E (smoothProd X Y) ⋙ toSheafColours _)
      (colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
        (Y := (schemePrestack X.obj).deRham) ((schemeDeRham k).map prod.fst))
      (colourPullback (X := (schemePrestack (smoothProd X Y).obj).deRham)
        (Y := (schemePrestack Y.obj).deRham) ((schemeDeRham k).map prod.snd)) := by
  let i : HasDerivedCategory.{w} (DModule (X.obj ⨯ Y.obj)) := h (smoothProd X Y)
  have := hasColimitsOfSizeShrink.{0, 0} (DModule (X.obj ⨯ Y.obj))
  refine ⟨additive_externalDModuleFunctor _ _, additive_externalDModuleFunctor_obj _ _,
    fun _ _ => inferInstance, ?_, hext.nonempty_iso X Y⟩
  exact isInvertedBy_totalPairs_restrictBifunctor fun _ _ =>
    isQuasicoherentDModule_externalProduct X.obj Y.obj

/-- The derived category of quasi-coherent D-modules on a smooth scheme. -/
@[implicit_reducible] def derivedQCModules (hP : smoothSeparatedFiniteType k P.toOver) :
    HasDerivedCategory.{w} (qcModules P).FullSubcategory :=
  h ⟨P.toOver, hP⟩

variable (E) in
/-- The crystals of complexes of quasi-coherent D-modules. -/
def smoothCrystals (hP : smoothSeparatedFiniteType k P.toOver) :
    letI := derivedQCModules hP
    DerivedCategory (qcModules P).FullSubcategory ⥤ sheafColours ((schemeDeRham k).obj P.toOver) :=
  E ⟨P.toOver, hP⟩ ⋙ toSheafColours _

/-- They are all crystals. -/
theorem isEquivalence_smoothCrystals (hE : ∀ X, (E X).IsEquivalence)
    (hP : smoothSeparatedFiniteType k P.toOver) : (smoothCrystals E hP).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (E ⟨P.toOver, hP⟩) (toSheafColours _) (hE _)
    (InfinityCat.Operators.isEquivalence_underlyingToColours (C := sheafTensor _))

/-- Pullback of crystals along maps of smooth schemes. -/
@[reducible] def smoothPull (f : P ⟶ Q) :
    sheafColours ((schemeDeRham k).obj Q.toOver) ⥤ sheafColours ((schemeDeRham k).obj P.toOver) :=
  colourPullback ((schemeDeRham k).map f.map)

/-- Inverse images of complexes have the pullbacks of crystals as values. -/
theorem nonempty_smoothCrystals_pull (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    (hP : smoothSeparatedFiniteType k P.toOver) (hQ : smoothSeparatedFiniteType k Q.toOver)
    (f : P ⟶ Q) :
    letI := derivedQCModules hP
    letI := derivedQCModules hQ
    haveI := additive_restrictFunctor (qcModules_pull f)
    Nonempty ((restrictFunctor (qcModules_pull f)).mapDerivedCategory ⋙
      smoothCrystals E hP ≅ smoothCrystals E hQ ⋙ smoothPull f) := by
  have h₁ := preservesFiniteLimits_transferDModule f.map
  have h₂ := preservesFiniteColimits_transferDModule f.map
  have h₃ := hloc ⟨Q.toOver, hQ⟩
  let d₁ : HasDerivedCategory.{w} (DModule Q.toOver) := h ⟨Q.toOver, hQ⟩
  let d₂ : HasDerivedCategory.{w} (DModule P.toOver) := h ⟨P.toOver, hP⟩
  obtain ⟨i⟩ := nonempty_mapDerivedCategory_transferDModule_iso f.map
    (hp (X := ⟨Q.toOver, hQ⟩) (Y := ⟨P.toOver, hP⟩) ⟨f.map⟩).some
  exact ⟨Functor.isoWhiskerRight i (toSheafColours _) ≪≫
    Functor.isoWhiskerLeft (E ⟨Q.toOver, hQ⟩) (toSheafColoursIso ((schemeDeRham k).map f.map))⟩

/-- External products of complexes have products of pullbacks of crystals as values. -/
theorem hasProductValues_smoothCrystals (hext : KeepsExternalProducts E)
    (hP : smoothSeparatedFiniteType k P.toOver) (hQ : smoothSeparatedFiniteType k Q.toOver) :
    letI := derivedQCModules hP
    letI := derivedQCModules hQ
    letI := derivedQCModules (smoothSeparatedFiniteType_tensor hP hQ)
    HasProductValues (restrictBifunctor (qcModules P) (qcModules Q) qcModules_ext)
      (smoothCrystals E hP) (smoothCrystals E hQ)
      (smoothCrystals E (smoothSeparatedFiniteType_tensor hP hQ)) (smoothPull (smoothFst P Q))
      (smoothPull (smoothSnd P Q)) := by
  rw [restrictBifunctor_qcModules]
  exact hext.hasProductValues ⟨P.toOver, hP⟩ ⟨Q.toOver, hQ⟩

end Derived

/-- **Crystals as values of D-modules on smooth schemes.** -/
def smoothDerivedSystem [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ∀ X, (E X).IsEquivalence)
    (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
    (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    (hext : KeepsExternalProducts E) :
    DerivedSystem (smoothExternalSystem k)
      (𝒞 := fun P => sheafColours ((schemeDeRham k).obj P.toOver))
      fun {P Q} => smoothPull (P := P) (Q := Q) where
  good P := smoothSeparatedFiniteType k P.toOver
  good_tensor := smoothSeparatedFiniteType_tensor
  prop := qcModules
  prop_pull := qcModules_pull
  prop_ext := qcModules_ext
  injectives := enoughInjectives_qcModules
  derived := derivedQCModules
  classes := hasSameClasses_qcModules
  crystals := smoothCrystals E
  isEquivalence := isEquivalence_smoothCrystals hE
  nonempty_pull := nonempty_smoothCrystals_pull hloc hp
  fst := smoothFst
  snd := smoothSnd
  tmap_fst := tmap_smoothFst
  tmap_snd := tmap_smoothSnd
  hasProductValues := hasProductValues_smoothCrystals hext

end SatakeTheory
