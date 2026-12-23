import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalFibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ChartArrows

/-!
# Crystals of D-modules over an affine open

Over an affine open of a smooth scheme, the crystal of a D-module is that of the module of its
sections over the differential operators.

## Main results

* `SatakeTheory.ExtendsReductionPoints.nonempty_derivedSections_iso`: complexes of D-modules.
* `SatakeTheory.ExtendsReductionPoints.nonempty_crystalOf_iso`: D-modules.
-/

universe w u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack InfinityCat
  DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor SSet
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

noncomputable section

namespace SatakeTheory.ExtendsReductionPoints

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ExtendsReductionPoints E) {X : (smoothSeparatedFiniteType k).FullSubcategory}
  {W : X.obj.left.Opens} (hW : IsAffineOpen W)

include hE in
/-- **Over an affine open the crystal of a complex of D-modules is that of its sections.** -/
theorem nonempty_derivedSections_iso :
    haveI := smooth_functions (k := k) hW
    ∀ {n : ℕ} (_ : CoordinateSystem k Γ(X.obj.left, W) (Fin n)),
    Nonempty ((openSections hW).mapDerivedCategory ⋙ Joint.moduleCrystal k Γ(X.obj.left, W) ≅
      E X ⋙ (hoFunctor.map (underlyingPullback
        ((schemeDeRham k).map (SmoothCrystalsLight.openPoint hW)))).toFunctor) := by
  have := smooth_functions (k := k) hW
  intro n c
  obtain ⟨i⟩ := hE.nonempty_openSections_iso hW _ (Joint.isCrystalFunctor_moduleCrystal _ _ c)
  obtain ⟨-, -, hloc, -⟩ := exists_isCrystalComparison_pullback.{w} k
  have := hloc X
  exact nonempty_iso_of_comp_iso (WA := (qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))
    (SmoothCrystalsLight.openSectionsComplex hW) (fromKFlat X.obj ⋙ DerivedCategory.Q)
    DerivedCategory.Q (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (fromKFlat X.obj)
      (openSections hW).mapDerivedCategoryFactors ≪≫ (Functor.associator _ _ _).symm)
    (i.symm ≪≫ (Functor.associator _ _ _).symm)

include hE in
/-- **Over an affine open the crystal of a D-module** is that of the module of its sections. -/
theorem nonempty_crystalOf_iso :
    haveI := smooth_functions (k := k) hW
    ∀ {n : ℕ} (_ : CoordinateSystem k Γ(X.obj.left, W) (Fin n)),
    Nonempty (openSections hW ⋙ DerivedCategory.singleFunctor _ 0 ⋙
        Joint.moduleCrystal k Γ(X.obj.left, W) ≅
      crystalOf E X ⋙ hoPull ((schemeDeRham k).map (SmoothCrystalsLight.openPoint hW))) := by
  have := smooth_functions (k := k) hW
  intro n c
  obtain ⟨i⟩ := hE.nonempty_derivedSections_iso hW c
  let F : DerivedCategory (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ⥤
    StableHomotopy (isStableCategory_qcoh _) := Joint.moduleCrystal k Γ(X.obj.left, W)
  let P := hoPull ((schemeDeRham k).map (SmoothCrystalsLight.openPoint hW))
  have r : openSections hW ⋙ DerivedCategory.singleFunctor _ 0 ⋙ F ≅ crystalOf E X ⋙ P :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((openSections hW).mapDerivedCategorySingleFunctor 0).symm F ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (DerivedCategory.singleFunctor _ 0) i ≪≫
          (Functor.associator _ _ _).symm
  exact ⟨r⟩

end SatakeTheory.ExtendsReductionPoints

end
