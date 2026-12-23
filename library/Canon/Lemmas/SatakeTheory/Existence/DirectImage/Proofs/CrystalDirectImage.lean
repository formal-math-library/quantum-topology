import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalUniversal
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateStrata

/-!
# The crystal of the direct image of a module

Let `f : X ⟶ Y` be a proper map of smooth schemes and `M` a holonomic D-module on `X` whose direct
image is a module `N`.  If `M` lives on an open and closed part of `X` over which `f` is smooth of
relative dimension `d`, then the crystal of `N` in degree `n` is the image of that of `M` in degree
`n + d` under the left adjoint of the pullback of crystals.

## Main results

* `SatakeTheory.exists_universalArrow_singleCrystal`
-/

noncomputable section

universe w t u

open AlgebraicGeometry CategoryTheory DerivedGeometry
open ClassicalLanglands (IsZeroOn IsHolonomicDModule holonomicComplexes directImage
  derivedInverseImage)
open ClassicalLanglands.ProperComparison (SmoothVariety restrictOpen openInclusion)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open Prestack (QCoh schemeDeRham sheafPullback underlyingPullback)

namespace SatakeTheory

section

open DerivedCategory

/-- A functor that takes an object in one degree to an object in this degree does so in all
degrees. -/
theorem nonempty_single_iso {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (F : DerivedCategory A ⥤ DerivedCategory B)
    [F.CommShift ℤ] {M : A} {N : B} {n : ℤ}
    (e : F.obj ((singleFunctor A n).obj M) ≅ (singleFunctor B n).obj N) (m : ℤ) :
    Nonempty (F.obj ((singleFunctor A m).obj M) ≅ (singleFunctor B m).obj N) :=
  have h : n - m + m = n := sub_add_cancel n m
  ⟨F.mapIso (((singleFunctors A).shiftIso (n - m) m n h).symm.app M) ≪≫
    (F.commShiftIso (n - m)).app _ ≪≫ (shiftFunctor _ (n - m)).mapIso e ≪≫
      ((singleFunctors B).shiftIso (n - m) m n h).app N⟩

/-- An exact functor takes an object in one degree to its value in this degree. -/
theorem nonempty_mapDerivedCategory_single_iso {A B : Type*} [Category* A] [Abelian A] [Category* B]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] {M : A} {N : B}
    (h : F.obj M = N) (m : ℤ) :
    Nonempty (F.mapDerivedCategory.obj ((singleFunctor A m).obj M) ≅
      (singleFunctor B m).obj N) := by
  subst h
  exact ⟨(F.mapDerivedCategorySingleFunctor m).app M⟩

end

/-- An open part of a variety with its inclusion. -/
theorem exists_openPart {k : Type u} [Field k] (X : (smoothSeparatedFiniteType k).FullSubcategory)
    (U : X.obj.left.Opens) :
    ∃ (Z : (smoothSeparatedFiniteType k).FullSubcategory) (j : Z ⟶ X)
      (_ : IsOpenImmersion j.hom.left), j.hom.left.opensRange = U ∧
        ∀ {T : Scheme.{u}} (f : X.obj.left ⟶ T) (d : ℕ), SmoothOfRelativeDimension d (U.ι ≫ f) →
          SmoothOfRelativeDimension d (j.hom.left ≫ f) :=
  ⟨restrictOpen X U, openInclusion X U, inferInstanceAs (IsOpenImmersion U.ι), U.opensRange_ι,
    fun _ _ h => h⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{t} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, (E Y).IsEquivalence)
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include hE hloc hpull in
/-- **The crystal of the direct image of a module** along a proper map, where the module lives on an
open and closed part over which the map is smooth. -/
theorem exists_universalArrow_singleCrystal {X Y : (smoothSeparatedFiniteType k).FullSubcategory}
    (f : X ⟶ Y) [IsProper f.hom.left] {U : X.obj.left.Opens} (hU : IsClosed (U : Set X.obj.left))
    (d : ℕ) [SmoothOfRelativeDimension d (U.ι ≫ f.hom.left)] {M : DModule X.obj}
    (hM : IsHolonomicDModule M.obj) (hMU : IsZeroOn M.obj ⟨_, hU.isOpen_compl⟩) {N : DModule Y.obj}
    (h : IsDirectImage f.hom M.obj N.obj) {m n : ℤ} (hmn : n + d = m) :
    ∃ η : (E X).obj ((DerivedCategory.singleFunctor _ m).obj M) ⟶
        (sheafPullback ((schemeDeRham k).map f.hom)).obj
          ((E Y).obj ((DerivedCategory.singleFunctor _ n).obj N)),
      (sheafPullback ((schemeDeRham k).map f.hom)).IsUniversalArrowTo η := by
  obtain ⟨Z, j, _, hr, hs⟩ := exists_openPart X U
  have := hE X
  have := hE Y
  have := hE Z
  have := hloc X
  have := hloc Y
  obtain ⟨i⟩ := hpull j
  obtain ⟨i'⟩ := hpull (j ≫ f)
  have hd : SmoothOfRelativeDimension d (j.hom ≫ f.hom).left := hs f.hom.left d ‹_›
  subst hr
  have : IsProper j.hom.left := by
    have := IsClosedImmersion.of_isPreimmersion j.hom.left hU
    infer_instance
  have := X.property.2.2
  have := Y.property.2.2
  have := Z.property.2.2
  obtain ⟨ej⟩ := nonempty_directImage_clopen_iso j.hom (M := M.obj) hU hMU m
  obtain ⟨e⟩ := h.nonempty_iso
  obtain ⟨e'⟩ := nonempty_single_iso (directImage f.hom) e m
  let c : (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map (j ≫ f).hom))).toFunctor ≅
      sheafPullback ((schemeDeRham k).map f.hom) ⋙ sheafPullback ((schemeDeRham k).map j.hom) :=
    eqToIso ((congrArg sheafPullback ((schemeDeRham k).map_comp j.hom f.hom)).trans
      (Prestack.sheafPullback_comp _ _))
  obtain ⟨s⟩ := nonempty_mapDerivedCategory_single_iso (A := DModule X.obj)
    (isQuasicoherentDModule X.obj).ι (M := M) (N := M.obj) rfl m
  obtain ⟨s'⟩ := nonempty_mapDerivedCategory_single_iso (A := DModule Y.obj)
    (isQuasicoherentDModule Y.obj).ι (M := N) (N := N.obj) rfl m
  have hM' : holonomicComplexes X.obj ((DerivedCategory.singleFunctor _ m).obj M.obj) :=
    (holonomicComplexes X.obj).prop_of_iso
      (((DerivedCategory.singleFunctors _).shiftIso (-m) m 0 (neg_add_cancel m)).app M.obj)
      ((holonomicComplexes X.obj).le_shift (-m) _
        (LanglandsSatake.holonomicComplexes_of_module hM))
  obtain ⟨η, hη⟩ := exists_universalArrow_crystal_part j.hom f.hom d
    (EX := E X) (EY := E Y) (EZ := E Z) (Hf := sheafPullback ((schemeDeRham k).map f.hom))
    (Hj := sheafPullback ((schemeDeRham k).map j.hom)) i
    (i' ≪≫ Functor.isoWhiskerLeft _ c)
    (M := (DerivedCategory.singleFunctor _ m).obj M)
    (K := (DerivedCategory.singleFunctor _ m).obj N)
    ((holonomicComplexes X.obj).prop_of_iso s.symm hM')
    ((directImage j.hom).mapIso ((derivedInverseImage j.hom).mapIso s) ≪≫ ej ≪≫ s.symm)
    ((directImage f.hom).mapIso s ≪≫ e' ≪≫ s'.symm)
  exact ⟨_, (Functor.IsUniversalArrowTo.postcomp_iff ((E Y).map
    (((DerivedCategory.singleFunctors _).shiftIso (d : ℤ) n m (by omega)).hom.app N)) η).2 hη⟩

end SatakeTheory

end
