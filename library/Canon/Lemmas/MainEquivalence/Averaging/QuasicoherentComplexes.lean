import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.QuasicoherentInverse

/-!
# Holonomic complexes of quasi-coherent D-modules

Holonomic complexes are complexes of quasi-coherent D-modules, and bounded complexes of these are
determined by the complexes of D-modules.  So pullbacks of their crystals are read off from derived
inverse images.

## Main results

* `SatakeTheory.MainEquivalence.exists_mapDerivedCategory_iso`: holonomic complexes.
* `SatakeTheory.MainEquivalence.nonempty_pullback_iso_of_derivedInverseImage`: pullbacks of crystals.
-/

noncomputable section

universe w₁ w₂ w₃ w₄ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands DerivedCategory
open DerivedGeometry.SmoothCrystals (fromKFlat)
open scoped ZeroObject

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w₁} (DModule X)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Complexes of quasi-coherent D-modules are bounded if they are as complexes of D-modules. -/
theorem bounded_of_mapDerivedCategory {K : DerivedCategory (DModule X)}
    (hK : TStructure.t.bounded ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj K)) :
    TStructure.t.bounded K :=
  (boundedHomologyIn_of_mapDerivedCategory (S := ⊤) _ ⟨hK, fun _ => trivial⟩).1

variable [CharZero k] [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

/-- Bounded complexes of quasi-coherent D-modules agree if they do as complexes of D-modules. -/
theorem nonempty_iso_of_mapDerivedCategory {K K' : DerivedCategory (DModule X)}
    (hK : TStructure.t.bounded K) (hK' : TStructure.t.bounded K')
    (e : (isQuasicoherentDModule X).ι.mapDerivedCategory.obj K ≅
      (isQuasicoherentDModule X).ι.mapDerivedCategory.obj K') : Nonempty (K ≅ K') := by
  have := hasExt_of_hasDerivedCategory (DModule X)
  have := hasExt_differentialOperatorSheaf X
  obtain ⟨_, _⟩ := FurtherTheory.full_and_faithful_bounded (C := DModule X)
    (isQuasicoherentDModule X).ι mapExtAddHom_bijective_dModule
  exact ⟨Bounded.ι.mapIso ((Bounded.ι ⋙ (isQuasicoherentDModule X).ι.mapDerivedCategory).preimageIso
    (X := ⟨K, hK⟩) (Y := ⟨K', hK'⟩) e)⟩

/-- **Holonomic complexes** are complexes of quasi-coherent D-modules. -/
theorem exists_mapDerivedCategory_iso
    {C : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hC : holonomicComplexes X C) : ∃ K : DerivedCategory (DModule X),
      Nonempty ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj K ≅ C) := by
  have := hasExt_of_hasDerivedCategory (DModule X)
  have := hasExt_differentialOperatorSheaf X
  obtain ⟨K, e⟩ := FurtherTheory.mem_essImage_bounded (C := DModule X) (isQuasicoherentDModule X).ι
    mapExtAddHom_bijective_dModule hC.1 fun i => ⟨⟨_, (hC.2 i).1.1⟩, ⟨Iso.refl _⟩⟩
  exact ⟨K.obj, e⟩

variable (f : X ⟶ Y) [Smooth Y.hom] [HasDerivedCategory.{w₂} (DModule Y)]
  [HasDerivedCategory.{w₄} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (W : MorphismProperty (isKFlatDModuleComplex Y).FullSubcategory)
  [(fromKFlat Y ⋙ Q).IsLocalization W] {CX CY : Type*} [Category* CX] [Category* CY]
  {EX : DerivedCategory (DModule X) ⥤ CX} [EX.IsEquivalence] {EY : DerivedCategory (DModule Y) ⥤ CY}
  {H : CY ⥤ CX} (i : transferKFlat f ⋙ (fromKFlat X ⋙ Q) ⋙ EX ≅ ((fromKFlat Y ⋙ Q) ⋙ EY) ⋙ H)

include W i in
/-- **Pullbacks of crystals** of bounded complexes are the crystals of their derived inverse
images. -/
theorem nonempty_pullback_iso_of_derivedInverseImage {K : DerivedCategory (DModule Y)}
    {M : DerivedCategory (DModule X)}
    (hK : TStructure.t.bounded ((isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K))
    (hM : TStructure.t.bounded ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M))
    (e : (derivedInverseImage f).obj ((isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K) ≅
      (isQuasicoherentDModule X).ι.mapDerivedCategory.obj M) :
    Nonempty (H.obj (EY.obj K) ≅ EX.obj M) := by
  obtain ⟨b, hb⟩ := (bounded_of_mapDerivedCategory hK).2
  have (c : Discrete PUnit.{1}) : ((Functor.fromPUnit K).obj c).IsLE b := hb
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso f W (L := EY ⋙ H ⋙ EX.inv)
    (Functor.isoWhiskerRight i.symm EX.inv ≪≫
      Functor.isoWhiskerLeft (transferKFlat f ⋙ fromKFlat X ⋙ Q) EX.asEquivalence.unitIso.symm)
    (Functor.fromPUnit K) b
  have j := (β.app ⟨⟨⟩⟩).symm ≪≫ e
  obtain ⟨φ⟩ := nonempty_iso_of_mapDerivedCategory (bounded_of_mapDerivedCategory
    (TStructure.t.bounded.prop_of_iso j.symm hM)) (bounded_of_mapDerivedCategory hM) j
  exact ⟨(EX.asEquivalence.counitIso.app (H.obj (EY.obj K))).symm ≪≫ EX.mapIso φ⟩

include W i in
/-- Crystals with derived inverse image zero have pullback zero. -/
theorem isZero_pullback_of_derivedInverseImage {K : DerivedCategory (DModule Y)}
    (hK : TStructure.t.bounded ((isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K))
    (h : IsZero ((derivedInverseImage f).obj
      ((isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K))) : IsZero (H.obj (EY.obj K)) := by
  have h₀ : IsZero ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj 0) :=
    (isQuasicoherentDModule X).ι.mapDerivedCategory.map_isZero (isZero_zero _)
  obtain ⟨e⟩ := nonempty_pullback_iso_of_derivedInverseImage f W i hK
    (TStructure.t.bounded.prop_of_isZero h₀) (h.iso h₀)
  exact (IsZero.of_full_of_faithful_of_isZero EX.inv _
    ((isZero_zero _).of_iso (EX.asEquivalence.unitIso.app _).symm)).of_iso e

end SatakeTheory.MainEquivalence

end
