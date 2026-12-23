import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.ProductOperators
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Crystals of differential operators on products

On a product of finitely many smooth schemes the crystal of the differential operators, as a
D-module, is the exterior product of those on the factors.  The differential operators on a product
of two schemes are an external product, and those on an open subscheme are the restriction.

## Main results

* `SatakeTheory.CoarseFunctor.isTensorOfCrystals_operatorModule`: products, by classes.

-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SSet
open ClassicalLanglands (openOperatorsEquiv openOperatorsIso sheafTensorTransferIso)
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LanglandsSpectral (colourPullback sheafColours toSheafColours)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The class of an exterior product is the product of the classes. -/
theorem toSkeleton_exteriorProduct_obj {ι : Type*} {𝒜 : ι → Type*} [∀ i, Category* (𝒜 i)]
    {D : Type*} [Category* D] [MonoidalCategory D] (F : ∀ i, 𝒜 i ⥤ D) (l : List ι) (C : ∀ i, 𝒜 i) :
    toSkeleton ((exteriorProduct F l).obj C) =
      (l.map fun i => toSkeleton ((F i).obj (C i))).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact Skeleton.toSkeleton_tensorObj _ _

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  {X Y : (smoothSeparatedFiniteType k).FullSubcategory}

/-- The class of the crystals of a D-module, in the monoidal category of sheaves. -/
theorem toSkeleton_eq_dModuleClass (M : DModule X.obj) (n : ℤ) :
    toSkeleton (C := sheafColours (schemePrestack X.obj).deRham)
      ((toSheafColours _).obj ((E X).obj ((singleFunctor _ n).obj M))) = dModuleClass E M n := by
  obtain ⟨F, ⟨⟨a⟩⟩⟩ := exists_isCrystalOfModule E M n
  exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨(toSheafColours _).mapIso a.symm⟩).trans
    (sheafClass_eq_dModuleClass_iff.2 ⟨a⟩)

/-- Isomorphic D-modules have crystals of the same class. -/
theorem dModuleClass_eq_of_iso {M N : DModule X.obj} (e : M ≅ N) (n : ℤ) :
    dModuleClass E M n = dModuleClass E N n := by
  obtain ⟨F, ⟨⟨a⟩⟩⟩ := exists_isCrystalOfModule E M n
  exact (sheafClass_eq_dModuleClass_iff.2 ⟨a⟩).symm.trans
    (sheafClass_eq_dModuleClass_iff.2 ⟨a ≪≫ (E X).mapIso ((singleFunctor _ n).mapIso e)⟩)

variable (hE : TakesExternalProducts E)

include hE in
/-- The crystal of differential operators on a product of two schemes. -/
theorem dModuleClass_operatorModule_prod :
    haveI : Smooth (X.obj ⨯ Y.obj).hom := (smoothProd X Y).property.1
    dModuleClass E (X := smoothProd X Y) (operatorModule (X.obj ⨯ Y.obj)) 0 =
      pullCrystalClass prod.fst (dModuleClass E (operatorModule X.obj) 0) *
        pullCrystalClass prod.snd (dModuleClass E (operatorModule Y.obj) 0) := by
  have : Smooth (X.obj ⨯ Y.obj).hom := (smoothProd X Y).property.1
  rw [← hE.dModuleClass_externalDModule]
  exact (dModuleClass_eq_of_iso (nonempty_external_operatorModule X.obj Y.obj).some 0).symm

include hE in
/-- The crystal of differential operators on a product of finitely many schemes. -/
theorem exists_dModuleClass_operatorModule {m : ℕ}
    (L : Fin (m + 1) → (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ (Z : (smoothSeparatedFiniteType k).FullSubcategory) (pr : ∀ i, Z.obj ⟶ (L i).obj),
      Nonempty (IsLimit (Fan.mk Z.obj pr)) ∧ dModuleClass E (operatorModule Z.obj) 0 =
        ∏ i, pullCrystalClass (pr i) (dModuleClass E (operatorModule (L i).obj) 0) := by
  induction m with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    have h := (limitConeOfUnique fun i => (L i).obj).isLimit
    refine ⟨L 0, fun i => eqToHom (by rw [Subsingleton.elim i 0]), ⟨h⟩, ?_⟩
    rw [Fin.prod_univ_one]
    exact (pullCrystalClass_id _ _).symm
  | succ m ih =>
    obtain ⟨Z, pr, ⟨hl⟩, h⟩ := ih fun i => L i.succ
    let p : ∀ i, (L 0).obj ⨯ Z.obj ⟶ (L i).obj := Fin.cases prod.fst fun i => prod.snd ≫ pr i
    have hp := extendFanIsLimit (fun i => (L i).obj) hl (prodIsProd _ Z.obj)
    refine ⟨smoothProd (L 0) Z, p, ⟨hp⟩, ?_⟩
    rw [Fin.prod_univ_succ]
    refine (dModuleClass_operatorModule_prod hE).trans ?_
    rw [h, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (pullCrystalClass_comp _ _ _).symm)

variable (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hloc hp

/-- The crystal of differential operators restricts to that of an open. -/
theorem dModuleClass_operatorModule_of_isOpenImmersion (j : Y.obj ⟶ X.obj)
    [IsOpenImmersion j.left] : dModuleClass E (operatorModule Y.obj) 0 =
      pullCrystalClass j (dModuleClass E (operatorModule X.obj) 0) := by
  rw [← dModuleClass_transferDModule hloc hp]
  exact (dModuleClass_eq_of_iso (nonempty_transferDModule_operatorModule_iso j).some 0).symm

include hE

/-- **Crystals of differential operators on a product** are tensor products of pullbacks. -/
theorem isTensorOfCrystals_operatorModule {m : ℕ}
    {L : Fin (m + 1) → (smoothSeparatedFiniteType k).FullSubcategory}
    {Z : (smoothSeparatedFiniteType k).FullSubcategory} {pr : ∀ i, Z.obj ⟶ (L i).obj}
    (hZ : IsLimit (Fan.mk Z.obj pr)) :
    IsTensorOfCrystals E (fun i => operatorModule (L i).obj) (fun _ => 0) pr
      (operatorModule Z.obj) 0 := by
  obtain ⟨Z', pr', ⟨hl⟩, h⟩ := exists_dModuleClass_operatorModule hE L
  let j : Z.obj ≅ Z'.obj := hZ.conePointUniqueUpToIso hl
  have hj (i) : j.hom ≫ pr' i = pr i := hZ.conePointUniqueUpToIso_hom_comp hl ⟨i⟩
  rw [isTensorOfCrystals_iff, dModuleClass_operatorModule_of_isOpenImmersion hloc hp j.hom, h,
    map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [← pullCrystalClass_comp, hj]

end SatakeTheory.CoarseFunctor
