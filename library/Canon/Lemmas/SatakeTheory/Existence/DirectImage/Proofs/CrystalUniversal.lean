import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.DModuleFunctors.Composition
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ClopenPart
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalPullback
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow

/-!
# Crystals of direct images

Let `E` compare complexes of D-modules with crystals, so that pullbacks of crystals are inverse
images.  Along a proper map `f`, smooth of relative dimension `d`, the left adjoint of the pullback
of crystals takes the crystal of a holonomic complex `M` to the crystal of `f_* M [d]`.  It is
enough that `f` is smooth on an open and closed part on which `M` lives.

## Main results

* `SatakeTheory.exists_universalArrow_crystal`: smooth maps.
* `SatakeTheory.exists_universalArrow_crystal_part`: complexes on a part.
-/

noncomputable section

universe w t t' t'' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
open ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations LanglandsSatake
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Z.hom] [IsSeparated Z.hom]
  [QuasiCompact Z.hom] [HasDerivedCategory.{t} (DModule X)] [HasDerivedCategory.{t'} (DModule Y)]
  [HasDerivedCategory.{t''} (DModule Z)]
  [(fromKFlat X ⋙ Q).IsLocalization ((qcQuasiIso X).inverseImage (fromKFlat X))]
  [(fromKFlat Y ⋙ Q).IsLocalization ((qcQuasiIso Y).inverseImage (fromKFlat Y))]
  {CX CY CZ : Type*} [Category* CX] [Category* CY] [Category* CZ]
  {EX : DerivedCategory (DModule X) ⥤ CX} [EX.IsEquivalence]
  {EY : DerivedCategory (DModule Y) ⥤ CY} [EY.IsEquivalence]
  {EZ : DerivedCategory (DModule Z) ⥤ CZ} [EZ.IsEquivalence]

omit [(fromKFlat X ⋙ Q).IsLocalization ((qcQuasiIso X).inverseImage (fromKFlat X))] in
/-- **The crystal of a direct image along a smooth proper map** of relative dimension `d`: it is
the image of the crystal under the left adjoint of pullback, up to the shift by `d`. -/
theorem exists_universalArrow_crystal (f : X ⟶ Y) [IsProper f.left] (d : ℕ)
    [hd : SmoothOfRelativeDimension d f.left] {H : CY ⥤ CX}
    (i : transferKFlat f ⋙ (fromKFlat X ⋙ Q) ⋙ EX ≅ ((fromKFlat Y ⋙ Q) ⋙ EY) ⋙ H)
    {M : DerivedCategory (DModule X)} {K : DerivedCategory (DModule Y)}
    (hM : holonomicComplexes X ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M))
    (e : (directImage f).obj ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M) ≅
      (isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K) :
    ∃ η : EX.obj M ⟶ H.obj (EY.obj (K⟦(d : ℤ)⟧)), H.IsUniversalArrowTo η := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : SmoothVariety k, Y'.obj = Y := ⟨⟨Y, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨f', rfl⟩ : ∃ f' : X ⟶ Y, f'.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  have : Smooth f'.hom.left := hd.smooth
  have : PreservesFiniteLimits (transferDModule f'.hom) :=
    preservesFiniteLimits_transferDModule f'.hom
  have : PreservesFiniteColimits (transferDModule f'.hom) :=
    preservesFiniteColimits_transferDModule f'.hom
  obtain ⟨θ⟩ := nonempty_mapDerivedCategory_transferDModule_iso f'.hom i
  have : IsProper (toSchemeHom f') := ‹_›
  have : SmoothOfRelativeDimension d (toSchemeHom f') := hd
  obtain ⟨η, hη⟩ := exists_universalArrow_transferDModule f' d hM e
  exact ⟨_, (Functor.IsUniversalArrowTo.map_equivalence_iff θ η).2 hη⟩

/-- **The crystal of a direct image along a proper map**, for complexes on an open and closed part
where this map is smooth of relative dimension `d`. -/
theorem exists_universalArrow_crystal_part (j : Z ⟶ X) (f : X ⟶ Y) [IsOpenImmersion j.left]
    [IsProper j.left] [IsProper f.left] (d : ℕ) [SmoothOfRelativeDimension d (j ≫ f).left]
    {Hf : CY ⥤ CX} {Hj : CX ⥤ CZ}
    (i : transferKFlat j ⋙ (fromKFlat Z ⋙ Q) ⋙ EZ ≅ ((fromKFlat X ⋙ Q) ⋙ EX) ⋙ Hj)
    (i' : transferKFlat (j ≫ f) ⋙ (fromKFlat Z ⋙ Q) ⋙ EZ ≅ ((fromKFlat Y ⋙ Q) ⋙ EY) ⋙ Hf ⋙ Hj)
    {M : DerivedCategory (DModule X)} {K : DerivedCategory (DModule Y)}
    (hM : holonomicComplexes X ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M))
    (hj : (directImage j).obj ((derivedInverseImage j).obj
      ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M)) ≅
        (isQuasicoherentDModule X).ι.mapDerivedCategory.obj M)
    (e : (directImage f).obj ((isQuasicoherentDModule X).ι.mapDerivedCategory.obj M) ≅
      (isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K) :
    ∃ η : EX.obj M ⟶ Hf.obj (EY.obj (K⟦(d : ℤ)⟧)), Hf.IsUniversalArrowTo η := by
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let Z' : SmoothVariety k := ⟨Z, ‹_›, ‹_›, ‹_›⟩
  let j' : Z' ⟶ X' := ObjectProperty.homMk j
  have := preservesFiniteLimits_transferDModule j
  have := preservesFiniteColimits_transferDModule j
  obtain ⟨θ⟩ := nonempty_derivedInverseImage_transferDModule_iso j
  let M' := (transferDModule j).mapDerivedCategory.obj M
  have hM' : holonomicComplexes Z ((isQuasicoherentDModule Z).ι.mapDerivedCategory.obj M') :=
    (holonomicComplexes Z).prop_of_iso ((shriekPullbackOpenIso j ≪≫
      (derivedInverseImageOpenIso j).symm).app _ ≪≫ θ.app M) (holonomicPreservation.pull j' _ hM)
  let ej := (directImage j).mapIso (θ.symm.app M) ≪≫ hj
  obtain ⟨c⟩ := DModuleFunctors.nonempty_directImage_comp_iso j f
  have : IsProper (j ≫ f).left := inferInstanceAs (IsProper (j.left ≫ f.left))
  obtain ⟨u, hu⟩ := exists_universalArrow_crystal j 0 i hM' ej
  obtain ⟨v, hv⟩ := exists_universalArrow_crystal (j ≫ f) d i' hM'
    (c.symm.app ⟨_, hM'⟩ ≪≫ (directImage f).mapIso ej ≪≫ e)
  have hσ := (Functor.IsUniversalArrowTo.postcomp_iff
    (EX.map ((shiftFunctorZero _ ℤ).hom.app M)) u).2 hu
  obtain ⟨η, rfl⟩ := (hσ _).2 v
  exact ⟨η, (Functor.IsUniversalArrowTo.comp_iff hσ η).1 hv⟩

end SatakeTheory

end
