import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.FlatModules
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SingleCrystals

/-!
# Pullbacks of crystals of flat D-modules

The pullback of the crystal of a flat D-module along any map of smooth schemes is the crystal of the
inverse image, naturally in the D-module.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_flatCrystal_pullback_iso`
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  SSet
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- Two descriptions of an inverse image on objects in degree zero. -/
theorem nonempty_single_pullback_iso {A A' F K K' C C' D D' B B' : Type*} [Category* A]
    [Category* A'] [Category* F] [Category* K] [Category* K'] [Category* C] [Category* C']
    [Category* D] [Category* D'] [Category* B] [Category* B'] {S : F ⥤ K} {κ : K ⥤ C} {ι : F ⥤ A}
    {s : A ⥤ C} (e : S ⋙ κ ≅ ι ⋙ s) {Q : C ⥤ D} {σ : A ⥤ D} (q : σ ≅ s ⋙ Q) {T : K ⥤ K'}
    {κ' : K' ⥤ C'} {Q' : C' ⥤ D'} {E' : D' ⥤ B'} {E : D ⥤ B} {P : B ⥤ B'}
    (i : T ⋙ (κ' ⋙ Q') ⋙ E' ≅ ((κ ⋙ Q) ⋙ E) ⋙ P) {M : C ⥤ C'} (j : κ ⋙ M ≅ T ⋙ κ') {t : A ⥤ A'}
    {s' : A' ⥤ C'} (m : s ⋙ M ≅ t ⋙ s') {σ' : A' ⥤ D'} (q' : σ' ≅ s' ⋙ Q') :
    Nonempty (ι ⋙ (σ ⋙ E) ⋙ P ≅ ι ⋙ t ⋙ σ' ⋙ E') :=
  ⟨Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight (Functor.isoWhiskerRight q E) P) ≪≫
    Functor.isoWhiskerRight e.symm (Q ⋙ E ⋙ P) ≪≫ Functor.isoWhiskerLeft S i.symm ≪≫
    Functor.isoWhiskerLeft S (Functor.isoWhiskerRight j.symm (Q' ⋙ E')) ≪≫
    Functor.isoWhiskerRight e (M ⋙ Q' ⋙ E') ≪≫
    Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight m (Q' ⋙ E')) ≪≫
    Functor.isoWhiskerLeft (ι ⋙ t) (Functor.isoWhiskerRight q'.symm E')⟩

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- A flat D-module as a K-flat complex. -/
def flatSingle : (flatDModules X).FullSubcategory ⥤ (isKFlatDModuleComplex X).FullSubcategory :=
  (isKFlatDModuleComplex X).lift ((flatDModules X).ι ⋙ (isQuasicoherentDModule X).ι ⋙
    HomologicalComplex.single _ (ComplexShape.up ℤ) 0) fun M => M.property

/-- Flat D-modules as K-flat complexes are complexes in degree zero. -/
def flatSingleIso : flatSingle X ⋙ fromKFlat X ≅
    (flatDModules X).ι ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0 :=
  Functor.fullyFaithfulCancelRight
    ((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ))
    (Functor.isoWhiskerLeft (flatSingle X) (fromKFlatIso X) ≪≫
      Functor.isoWhiskerLeft (flatDModules X).ι
        (HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X).ι _ 0).symm)

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
  [HasDerivedCategory.{w} (DModule X.obj)] [HasDerivedCategory.{w'} (DModule Y.obj)]
  {E : DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  {E' : DerivedCategory (DModule Y.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

/-- **Pullbacks of crystals of flat D-modules** are the crystals of the inverse images. -/
theorem nonempty_flatCrystal_pullback_iso (f : Y ⟶ X)
    (i : transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E' ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor) :
    Nonempty ((flatDModules X.obj).ι ⋙ (singleFunctor (DModule X.obj) 0 ⋙ E) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor ≅
      (flatDModules X.obj).ι ⋙ transferDModule f.hom ⋙ singleFunctor (DModule Y.obj) 0 ⋙ E') :=
  nonempty_single_pullback_iso (flatSingleIso X.obj)
    (DerivedCategory.singleFunctorIsoCompQ (DModule X.obj) 0) i
    (nonempty_fromKFlat_transfer_iso f.hom).some
    (HomologicalComplex.singleMapHomologicalComplex (transferDModule f.hom) _ 0)
    (DerivedCategory.singleFunctorIsoCompQ (DModule Y.obj) 0)

end SatakeTheory.CoarseFunctor
