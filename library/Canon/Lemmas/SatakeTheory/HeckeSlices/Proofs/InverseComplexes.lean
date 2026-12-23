import Canon.Lemmas.ClassicalLanglands.SixOperations.Assembly
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.QuasicoherentInverse
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons

/-!
# Inverse images of crystals of complexes

The inverse image of the crystal of a complex of D-modules that is bounded above is the crystal of
its derived inverse image.

## Main results

* `SatakeTheory.HeckeSlices.AreComparisons.exists_pullback_iso`
* `SatakeTheory.HeckeSlices.holonomicComplexes_derivedInverseImage`: inverse images of holonomic
  complexes are holonomic.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory DerivedGeometry LanglandsStatement LanglandsTheory
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Inverse images of holonomic complexes are holonomic.** -/
theorem holonomicComplexes_derivedInverseImage [IsAlgClosed k]
    {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    (hK : holonomicComplexes Y.obj K) :
    holonomicComplexes Z.obj ((derivedInverseImage f.hom).obj K) := by
  have := Y.property.2.2
  have := Z.property.2.2
  refine holonomicComplexes_derivedInverseImage_of_closed
    (fun {X Y} _ _ _ _ _ _ g hg N hN => ?_) f.hom hK
  let g' : (⟨X, ‹_›, ‹_›, ‹_›⟩ : SmoothVariety k) ⟶ ⟨Y, ‹_›, ‹_›, ‹_›⟩ := ObjectProperty.homMk g
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  exact holonomicComplexes_derivedInverseImage_of_rightComparison g
    (nonempty_rightComparison g' hg) hN

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}

/-- **Inverse images of the crystals of complexes** are those of the derived inverse images. -/
theorem AreComparisons.exists_pullback_iso (hE : AreComparisons E)
    {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y)
    {K : DerivedCategory (DModule Y.obj)} (b : ℤ) [K.IsLE b] :
    ∃ J : DerivedCategory (DModule Z.obj),
      Nonempty ((SSet.hoFunctor.map (Prestack.underlyingPullback
        ((Prestack.schemeDeRham k).map f.hom))).toFunctor.obj ((E Y).obj K) ≅ (E Z).obj J) ∧
      Nonempty ((isQuasicoherentDModule Z.obj).ι.mapDerivedCategory.obj J ≅
        (derivedInverseImage f.hom).obj
          ((isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj K)) := by
  have := hE.isLocalization Y
  have := (hE.isCrystalComparison Z).isEquivalence
  obtain ⟨i⟩ := hE.nonempty_pullback f
  let L := E Y ⋙ (SSet.hoFunctor.map (Prestack.underlyingPullback
    ((Prestack.schemeDeRham k).map f.hom))).toFunctor ⋙ (E Z).inv
  have (c : Discrete PUnit.{1}) : (((Functor.const _).obj K).obj c).IsLE b := ‹_›
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso f.hom
    ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)) (L := L)
    (Functor.isoWhiskerRight i.symm (E Z).inv ≪≫ Functor.isoWhiskerLeft
      (transferKFlat f.hom ⋙ fromKFlat Z.obj ⋙ DerivedCategory.Q) (E Z).asEquivalence.unitIso.symm)
    ((Functor.const (Discrete PUnit.{1})).obj K) b
  exact ⟨L.obj K, ⟨((E Z).asEquivalence.counitIso.app _).symm⟩, ⟨(β.app ⟨⟨⟩⟩).symm⟩⟩

end SatakeTheory.HeckeSlices

end
