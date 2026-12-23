import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.Kashiwara
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.OneDegree
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.QuasicoherentInverse

/-!
# Inverse images of quasi-coherent D-modules supported on a closed subscheme

Along a closed immersion of codimension `c` of smooth schemes the derived inverse image of the
direct image of a quasi-coherent D-module is the module in degree `-c`, naturally.

## Main results

* `SatakeTheory.nonempty_closedInverse_iso`: the derived inverse image.
* `SatakeTheory.nonempty_closedCrystal_iso`: the same for crystals.
-/

noncomputable section

universe w₁ w₂ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands DerivedCategory
open ClassicalLanglands.SixOperations
open DerivedGeometry.SmoothCrystals (fromKFlat)

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [HasDerivedCategory.{w₁} (DModule X)] [HasDerivedCategory.{w₂} (DModule Y)]

/-- **The inverse image of a direct image** along a closed immersion of codimension `c` is the
module, shifted by `c`. -/
theorem nonempty_closedInverse_iso {c m n : ℤ} (hn : c + n = m)
    (hc : ∀ p : ℕ × ℕ, dimensionPairLocus g p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c)
    (W : MorphismProperty (isKFlatDModuleComplex Y).FullSubcategory)
    [(fromKFlat Y ⋙ Q).IsLocalization W]
    {L : DerivedCategory (DModule Y) ⥤ DerivedCategory (DModule X)}
    (e : (fromKFlat Y ⋙ Q) ⋙ L ≅ transferKFlat g ⋙ fromKFlat X ⋙ Q) {C : Type*} [Category* C]
    {F : C ⥤ DModule X} {F' : C ⥤ DModule Y}
    (θ : F ⋙ (isQuasicoherentDModule X).ι ⋙ pushforwardDModule g ≅
      F' ⋙ (isQuasicoherentDModule Y).ι) :
    Nonempty (F' ⋙ singleFunctor _ m ⋙ L ≅ F ⋙ singleFunctor _ n) := by
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let (p : ℕ × ℕ) := HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus g p) (differentialOperatorSheaf X)))
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  obtain ⟨β⟩ := nonempty_derivedInverseImage_iso g W e (singleFunctor _ m) m
  obtain ⟨κ⟩ := nonempty_pushforwardDModule_shriekPullback_iso g m
  let σ : shriekPullback g ≅ derivedInverseImage g ⋙ shiftFunctor _ (-c) :=
    Functor.isoWhiskerLeft (derivedInverseImage g)
      (componentShiftCongr (pairwise_disjoint_dimensionPairLocus g) (iSup_dimensionPairLocus g)
        hc ≪≫ componentShiftConstIso _ _ (-c))
  exact nonempty_iso_singleFunctor_of_push (isQuasicoherentDModule X).ι (isQuasicoherentDModule Y).ι
    hn σ κ β θ

/-- **Restriction of the crystal of a direct image.**  Let `E` and `E'` read complexes of D-modules
on `X` and on `Y` as crystals, and `H` the pullback of crystals.  Then `H` takes the crystal of the
direct image of a module to the crystal of the module, shifted by the codimension. -/
theorem nonempty_closedCrystal_iso {c m n : ℤ} (hn : c + n = m)
    (hc : ∀ p : ℕ × ℕ, dimensionPairLocus g p ≠ ⊥ → (p.1 : ℤ) - p.2 = -c)
    (W : MorphismProperty (isKFlatDModuleComplex Y).FullSubcategory)
    [(fromKFlat Y ⋙ Q).IsLocalization W] {CX CY : Type*} [Category* CX] [Category* CY]
    {E : DerivedCategory (DModule X) ⥤ CX} [E.IsEquivalence]
    {E' : DerivedCategory (DModule Y) ⥤ CY} {H : CY ⥤ CX}
    (i : transferKFlat g ⋙ (fromKFlat X ⋙ Q) ⋙ E ≅ ((fromKFlat Y ⋙ Q) ⋙ E') ⋙ H)
    {C : Type*} [Category* C] {F : C ⥤ DModule X} {F' : C ⥤ DModule Y}
    (θ : F ⋙ (isQuasicoherentDModule X).ι ⋙ pushforwardDModule g ≅
      F' ⋙ (isQuasicoherentDModule Y).ι) :
    Nonempty (F' ⋙ singleFunctor _ m ⋙ E' ⋙ H ≅ F ⋙ singleFunctor _ n ⋙ E) := by
  obtain ⟨e⟩ := nonempty_closedInverse_iso g hn hc W (L := E' ⋙ H ⋙ E.inv)
    (Functor.isoWhiskerRight i.symm E.inv ≪≫
      Functor.isoWhiskerLeft (transferKFlat g ⋙ fromKFlat X ⋙ Q) E.asEquivalence.unitIso.symm) θ
  exact ⟨Functor.isoWhiskerLeft (F' ⋙ singleFunctor _ m ⋙ E' ⋙ H)
    E.asEquivalence.counitIso.symm ≪≫ Functor.isoWhiskerRight e E⟩

end SatakeTheory
