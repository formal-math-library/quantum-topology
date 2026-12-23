import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalWindow

/-!
# Comparisons of D-modules and crystals on all smooth schemes

## Main definition

* `SatakeTheory.HeckeSlices.AreComparisons`: comparisons that are compatible with inverse images and
  take the structure sheaves to the crystals of functions.
-/

universe w u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory SSet
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SmoothCrystals (fromKFlat qcQuasiIso)

noncomputable section

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]

/-- Comparisons of the derived categories of D-modules with crystals on all smooth schemes, which
are compatible with inverse images. -/
structure AreComparisons (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)) : Prop where
  isCrystalComparison (Y) : IsCrystalComparison Y (E Y)
  isLocalization (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj))
  /-- They are compatible with inverse images. -/
  nonempty_pullback {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y) :
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor)
  /-- The structure sheaves are the crystals of functions. -/
  nonempty_unit (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham))
  /-- They come from one family, which consists of values of complexes over points in reductions. -/
  extendsReductionPoints : ExtendsReductionPoints E

end SatakeTheory.HeckeSlices

end
