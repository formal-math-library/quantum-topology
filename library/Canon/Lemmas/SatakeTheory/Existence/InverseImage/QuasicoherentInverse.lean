import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.PullbackTuples
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.KFlatInverseImage
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.LocalisedComparison

/-!
# Inverse images of complexes of quasi-coherent D-modules

The inverse image of K-flat complexes of quasi-coherent D-modules passes to derived categories.  On
complexes bounded above it is the derived inverse image of sheaves of D-modules.

## Main results

* `SatakeTheory.nonempty_derivedInverseImage_iso`.
-/

noncomputable section

universe w₁ w₂ w₃ w₄ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands DerivedCategory
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] [HasDerivedCategory.{w₁} (DModule X)] [HasDerivedCategory.{w₂} (DModule Y)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

variable (X) in
/-- K-flat complexes of quasi-coherent D-modules as complexes of sheaves of D-modules. -/
def kFlatSheafIso :
    (fromKFlat X ⋙ Q) ⋙ (isQuasicoherentDModule X).ι.mapDerivedCategory ≅
      (isKFlatDModuleComplex X).ι ⋙ Q :=
  Functor.isoWhiskerLeft (fromKFlat X) (isQuasicoherentDModule X).ι.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight (fromKFlatIso X) Q

/-- A functor between full subcategories, in the category itself. -/
private def mapFullSubcategoryCompι {C D : Type*} [Category* C] [Category* D]
    {R : ObjectProperty C} {S : ObjectProperty D} (F : C ⥤ D) (h : ∀ {K}, R K → S (F.obj K)) :
    mapFullSubcategory F h ⋙ S.ι ≅ R.ι ⋙ F :=
  S.liftCompιIso _ _

/-- **The inverse image of quasi-coherent complexes** bounded above is the derived inverse image. -/
theorem nonempty_derivedInverseImage_iso
    (W : MorphismProperty (isKFlatDModuleComplex Y).FullSubcategory)
    [(fromKFlat Y ⋙ Q).IsLocalization W]
    {L : DerivedCategory (DModule Y) ⥤ DerivedCategory (DModule X)}
    (e : (fromKFlat Y ⋙ Q) ⋙ L ≅ transferKFlat f ⋙ fromKFlat X ⋙ Q) {C : Type*} [Category* C]
    (S : C ⥤ DerivedCategory (DModule Y)) (b : ℤ) [∀ c, (S.obj c).IsLE b] :
    Nonempty (S ⋙ (isQuasicoherentDModule Y).ι.mapDerivedCategory ⋙ derivedInverseImage f ≅
      S ⋙ L ⋙ (isQuasicoherentDModule X).ι.mapDerivedCategory) := by
  refine nonempty_localisedIso W (kFlatSheafIso Y) (kFlatSheafIso X)
    (by exact mapFullSubcategoryCompι _ (isKFlatDModuleComplex_transferComplex f))
    (RelativeBimodule.tensorComplexAugmentation (constantsHom Y) (transferBimodule f))
    (RelativeBimodule.derivedTensorFactors (constantsHom Y) (transferBimodule f)) e S
    fun c K i => ⟨K.obj, rfl, ?_⟩
  have : K.obj.IsLE b := by
    have := Adjunction.isLE_mapDerivedCategory_obj (F := (isQuasicoherentDModule Y).ι) (S.obj c) b
    exact (isLE_Q_obj_iff _ _).1 (TStructure.t.isLE_of_iso
      ((isQuasicoherentDModule Y).ι.mapDerivedCategory.mapIso i.symm ≪≫ (kFlatSheafIso Y).app K) b)
  exact (isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_tensorComplexAugmentation_of_isKFlat f K.obj b
    fun y => isKFlat_functionStalk y K.property)

end SatakeTheory
