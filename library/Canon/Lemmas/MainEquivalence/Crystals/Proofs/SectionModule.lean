import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemePoints
import Canon.Lemmas.MainEquivalence.ProjectiveLine.DerivedGenerator

/-!
# The global sections of crystals on smooth affine schemes

A crystal on a smooth affine scheme has a module of global sections over the differential operators.
The free crystal is a free generator for these modules. The sections of an inverse image along a
flat map are the inverse image of the module.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.sectionModule`: the module of global sections.
* `SatakeTheory.CoarseFunctor.Joint.freeCrystal`: the free crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isFreeGenerator_crystalUnit`: it is a free generator.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_sectionModule_iso`: inverse images.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite
open DerivedGeometry.SmoothCrystals (inverseImage)

namespace SatakeTheory.CoarseFunctor.Joint

variable (k : Type u) [Field k] [CharZero k]

/-- Crystals on an affine scheme. -/
abbrev AffineCrystals (A : Type u) [CommRing A] [Algebra k A] : Type (u + 1) :=
  Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))))

variable {k} in
theorem inverse_schemePoints_map_id (W : Over (Spec (CommRingCat.of k))) :
    inverse ((Scheme.schemePoints (CommRingCat.of k)).map (𝟙 W)) = 𝟭 _ :=
  (congrArg inverse ((Scheme.schemePoints (CommRingCat.of k)).map_id W)).trans
    ((congrArg hoPull ((functorDeRham k).map_id _)).trans
      ((congrArg (StableHomotopy.map _ _) (Prestack.underlyingPullback_id _)).trans
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (A : Type u) [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- The crystals of complexes of modules over the operators. -/
abbrev complexCrystal : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    AffineCrystals k A :=
  moduleCrystal k A

instance : (complexCrystal k A).IsEquivalence :=
  isEquivalence_moduleCrystal k A

/-- **The module of global sections** of a crystal on a smooth affine scheme. -/
def sectionModule : AffineCrystals k A ⥤ ModuleCat.{u} (differentialOperators k A) :=
  (complexCrystal k A).inv ⋙ DerivedCategory.homologyFunctor _ 0

instance : (sectionModule k A).IsHomological :=
  DerivedCategory.isHomological_comp_homologyFunctor _

/-- **The sections of a crystal are linear** in the crystal. -/
instance : (sectionModule k A).Linear k := by
  let i := 𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)))
  have : Algebra.Smooth k ((ClassicalPrestack.ofFunctor ((Scheme.schemePoints
    (CommRingCat.of k)).obj _)).p.obj (Frame.schemePoint i)) := ‹Algebra.Smooth k A›
  have h := linear_chartModule (Frame.schemePoint i)
  rw [chartModule_schemePoint i, inverse_schemePoints_map_id] at h
  exact h

/-- **The free crystal** of rank one. -/
def freeCrystal : AffineCrystals k A :=
  (complexCrystal k A).obj (DerivedCategory.freeObject _)

/-- The unit section of the free crystal. -/
def crystalUnit : (sectionModule k A).obj (freeCrystal k A) :=
  ((DerivedCategory.homologyFunctor _ 0).map
    ((complexCrystal k A).asEquivalence.unitIso.hom.app (DerivedCategory.freeObject _))).hom
      (DerivedCategory.freeSection _)

/-- **The free crystal is a free generator** for the modules of global sections. -/
theorem isFreeGenerator_crystalUnit : IsFreeGenerator (sectionModule k A) (crystalUnit k A) :=
  (DerivedCategory.isFreeGenerator_freeSection _).ofEquivalence (complexCrystal k A)
    (nonempty_moduleCrystal_shift_iso k A)

variable {k A} {B : Type u} [CommRing B] [Algebra k B] [Algebra.Smooth k B] (f : A →ₐ[k] B)

/-- **The sections of an inverse image** along a flat map are the inverse image. -/
theorem nonempty_sectionModule_iso (hf : f.toRingHom.Flat) :
    letI := f.toRingHom.toAlgebra
    haveI : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
    Nonempty (sectionModule k A ⋙ inverseImage k A B ≅
      inverse ((Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op)) ⋙ sectionModule k B) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.Flat A B := hf
  obtain ⟨_, _⟩ := SmoothCrystals.preservesFiniteLimits_colimits_inverseImage (k := k)
    (R := A) (S := B)
  obtain ⟨e⟩ := nonempty_inv_square (r := 𝟭 (AffineCrystals k A)) (E := complexCrystal k A)
    (E' := complexCrystal k B) (Functor.leftUnitor _) (derivedPullbackCompModuleCrystal f)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  exact ⟨Functor.isoWhiskerLeft (complexCrystal k A).inv
    (((inverseImage k A B).mapDerivedHomologyIso 0).symm ≪≫
      Functor.isoWhiskerRight d.symm _) ≪≫ Functor.isoWhiskerRight e _⟩

end SatakeTheory.CoarseFunctor.Joint

end
