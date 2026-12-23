import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.CoherentCompact
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ExactUniversal
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProperSmooth
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback

/-!
# The direct image along a smooth proper map as a universal quasi-coherent D-module

Let `f : X ⟶ Y` be a proper map of smooth varieties, smooth of relative dimension `d`, and `M` a
holonomic complex of quasi-coherent D-modules on `X`.  Then the maps from `f_* M [d]` to any complex
`N` of quasi-coherent D-modules on `Y` are the maps from `M` to the inverse image of `N`.

## Main results

* `SatakeTheory.exists_universalArrow_transferDModule`
-/

noncomputable section

universe w w' t t' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
open ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations LanglandsSatake

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
  [Smooth X.hom]

/-- The inverse image keeps coproducts. -/
theorem preservesColimitsOfShape_transferDModule (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (transferDModule f) := by
  have : PreservesColimitsOfShape (Discrete J) (transferBimodule f).sheafTensorOnSheaves :=
    (transferBimodule f).sheafTensorAdjunction.leftAdjoint_preservesColimits.1
  have : PreservesColimitsOfShape (Discrete J) (transferDModule f ⋙ (isQuasicoherentDModule Y).ι) :=
    preservesColimitsOfShape_of_natIso ((isQuasicoherentDModule Y).liftCompιIso
      ((isQuasicoherentDModule X).ι ⋙ (transferBimodule f).sheafTensorOnSheaves) _).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (isQuasicoherentDModule Y).ι

/-- The derived inverse image along a smooth map is the inverse image of quasi-coherent modules. -/
theorem nonempty_derivedInverseImage_transferDModule_iso [Smooth f.left]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{t} (DModule X)] [HasDerivedCategory.{t'} (DModule Y)]
    [PreservesFiniteLimits (transferDModule f)] [PreservesFiniteColimits (transferDModule f)] :
    Nonempty ((isQuasicoherentDModule X).ι.mapDerivedCategory ⋙ derivedInverseImage f ≅
      (transferDModule f).mapDerivedCategory ⋙
        (isQuasicoherentDModule Y).ι.mapDerivedCategory) := by
  have hflat := isStalkFlat_transferBimodule f
  have := hflat.preservesFiniteLimits_sheafTensorOnSheaves
  have := hflat.preservesFiniteColimits_sheafTensorOnSheaves
  exact ⟨Functor.isoWhiskerLeft _
      (RelativeBimodule.derivedTensorIsoOfExact (constantsHom X) (transferBimodule f)) ≪≫
    ((isQuasicoherentDModule X).ι.mapDerivedComp _).symm ≪≫
    NatIso.mapDerived (G := transferDModule f ⋙ (isQuasicoherentDModule Y).ι)
      ((isQuasicoherentDModule Y).liftCompιIso _ _).symm ≪≫
    (transferDModule f).mapDerivedComp _⟩

end

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{t} (DModule X)]

/-- Bounded complexes of quasi-coherent D-modules have the same maps among all D-modules. -/
theorem bijective_map_dModule {M N : DerivedCategory (DModule X)}
    (hM : TStructure.t.bounded M) (hN : TStructure.t.bounded N) :
    Function.Bijective ((isQuasicoherentDModule X).ι.mapDerivedCategory.map : (M ⟶ N) → _) :=
  have := hasExt_of_hasDerivedCategory (isQuasicoherentDModule X).FullSubcategory
  have := hasExt_differentialOperatorSheaf X
  bijective_map_of_bounded (isQuasicoherentDModule X).ι mapExtAddHom_bijective_dModule hM hN

end

section

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{t} (DModule X)]

/-- Holonomic complexes of quasi-coherent D-modules have bounded coherent cohomology. -/
theorem boundedHomologyIn_coherentDModules [Smooth X.hom] {M : DerivedCategory (DModule X)}
    (hM : holonomicComplexes X ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M)) :
    boundedHomologyIn (coherentDModules X) M :=
  boundedHomologyIn_of_mapDerivedCategory _ ⟨hM.1, fun i => (hM.2 i).1⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y : SmoothVariety k} (f : X ⟶ Y) [IsProper (toSchemeHom f)] (d : ℕ)
  [hd : SmoothOfRelativeDimension d (toSchemeHom f)]
  [HasDerivedCategory.{t} (DModule X.obj)] [HasDerivedCategory.{t'} (DModule Y.obj)]
  [PreservesFiniteLimits (transferDModule f.hom)]
  [PreservesFiniteColimits (transferDModule f.hom)]
  {M : DerivedCategory (DModule X.obj)} {K : DerivedCategory (DModule Y.obj)}
  (hM : holonomicComplexes X.obj ((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj M))
  (e : (directImage f.hom).obj ((isQuasicoherentDModule X.obj).ι.mapDerivedCategory.obj M) ≅
    (isQuasicoherentDModule Y.obj).ι.mapDerivedCategory.obj K)

include hM e in
/-- **The direct image along a smooth proper map**, among quasi-coherent D-modules. -/
theorem exists_universalArrow_transferDModule :
    ∃ η : M ⟶ (transferDModule f.hom).mapDerivedCategory.obj (K⟦(d : ℤ)⟧),
      ∀ N, Function.Bijective fun φ : K⟦(d : ℤ)⟧ ⟶ N =>
        η ≫ (transferDModule f.hom).mapDerivedCategory.map φ := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  have : Smooth f.hom.left := hd.smooth
  have := isNoetherian_left_of_smooth (X := X.obj)
  have := isNoetherian_left_of_smooth (X := Y.obj)
  have : X.obj.left.IsSeparated := ⟨by rw [← terminal.comp_from X.obj.hom]; infer_instance⟩
  have : Y.obj.left.IsSeparated := ⟨by rw [← terminal.comp_from Y.obj.hom]; infer_instance⟩
  have (J : Type u) := preservesColimitsOfShape_transferDModule f.hom J
  have hX := boundedHomologyIn_coherentDModules hM
  obtain ⟨η₀, hη₀⟩ := exists_universalArrow_directImage f d hM
  exact exists_universalArrow_of_generators (transferDModule f.hom)
    (i := (isQuasicoherentDModule X.obj).ι) (j := (isQuasicoherentDModule Y.obj).ι)
    bijective_map_dModule bijective_map_dModule
    (nonempty_derivedInverseImage_transferDModule_iso f.hom).some hX.1
    (boundedHomologyIn_coherentDModules
      ((holonomicComplexes Y.obj).prop_of_iso e (holonomicPreservation.push f _ hM))) e η₀ hη₀
    (factorsFiniteSums_of_isCoherentDModule hX)
    (fun N hN => factorsFiniteSums_of_isCoherentDModule hN) exists_coherent_generators

end SatakeTheory

end
