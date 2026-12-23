import Canon.Lemmas.MainEquivalence.Averaging.Proofs.SatakeTower
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples
import Canon.Lemmas.MainEquivalence.Deformations.LinearDuality
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DualisableCrystals
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Duality
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure

/-!
# Poincaré duality for sheaves with duals on a curve

Sheaves with duals on the de Rham prestack of a curve are crystals of holonomic D-modules.  So one
functional on the second cohomology of the structure sheaf pairs the vectors of such a sheaf
perfectly with its maps to the second shift of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_functional_colours`: crystals with functionals.
* `SatakeTheory.MainEquivalence.exists_traceFunctional`: Poincaré duality.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet (Quasicategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveColours hasShiftColours hasZeroObjectColours additiveShiftColours
  pretriangulatedColours linearColours commShiftPullback isTriangulated_pullbackColourMap
  linear_pullbackColourMap commShiftToColours isTriangulated_toColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Functionals on the cohomology of crystals**: a duality with the functions for complexes of
D-modules is one with the unit for their crystals. -/
theorem exists_functional_colours
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    {X : (smoothSeparatedFiniteType k).FullSubcategory} (hE : IsCrystalComparison X (E X))
    (hL : ∀ K (c : k), (E X).map (c • 𝟙 K) = sectionScalar ((E X).obj K) c) {T : Prestack k}
    (p : T ⟶ (schemePrestack X.obj).deRham) [(pullbackColourMap hm p).IsEquivalence]
    {O : DerivedCategory (DModule X.obj)}
    (i : (E X).obj O ≅ unitObject (schemePrestack X.obj).deRham) {n : ℤ}
    (ν : Module.Dual k (O ⟶ O⟦n⟧)) :
    ∃ ν' : Module.Dual k (𝟙_ (ColoursQCoh hm T) ⟶ (𝟙_ (ColoursQCoh hm T))⟦n⟧),
      ∀ {N : DerivedCategory (DModule X.obj)} {V : ColoursQCoh hm T}
        (_ : (pullbackColourMap hm p).obj ((toColours hm _).obj ((E X).obj N)) ≅ V),
        Function.Bijective (fun y : O ⟶ N => ν.comp (Linear.leftComp k _ y)) →
          Function.Bijective fun y : 𝟙_ _ ⟶ V => ν'.comp (Linear.leftComp k _ y) := by
  have : (E X).IsEquivalence := hE.isEquivalence
  have : (E X).Additive := Functor.additive_of_preserves_binary_products _
  have : (E X).Linear k := (Functor.linear_iff _ _).2 fun K c =>
    (hL K c).trans (sectionScalar_eq_smul_id ((E X).obj K) c)
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hm (schemePrestack X.obj).deRham
  obtain ⟨s⟩ := nonempty_shift_iso_of_isCrystalComparison hE O n
  let G := toColours hm _ ⋙ pullbackColourMap hm p
  let e : G.obj ((E X).obj O) ≅ 𝟙_ _ := (pullbackColourMap hm p).mapIso
    ((toColours hm _).mapIso i ≪≫ j) ≪≫ (Functor.Monoidal.εIso (pullbackColourMap hm p)).symm
  exact exists_functional_of_isEquivalence (E X ⋙ G) e
    (G.mapIso s.symm ≪≫ (G.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e) ν

variable [IsAlgClosed k]

/-- `exists_traceFunctional`, for an object of the category of smooth schemes. -/
theorem exists_traceFunctional_of_smooth (X : (smoothSeparatedFiniteType k).FullSubcategory)
    [IsSmoothProjectiveCurve X.obj.hom] {T : Prestack k} (p : T ⟶ (schemePrestack X.obj).deRham)
    [(pullbackColourMap hm p).IsEquivalence] :
    ∃ ν : Module.Dual k (𝟙_ (ColoursQCoh hm T) ⟶ (𝟙_ (ColoursQCoh hm T))⟦(2 : ℤ)⟧),
      ∀ (V V' : ColoursQCoh hm T) [ExactPairing V V'],
        Function.Bijective fun s : 𝟙_ _ ⟶ V => ν.comp (Linear.leftComp k _ s) := by
  let _ (X : (smoothSeparatedFiniteType k).FullSubcategory) : HasDerivedCategory (DModule X.obj) :=
    HasDerivedCategory.standard _
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X.obj))
  obtain ⟨E, hE, -, -, hL, hO, -, hR⟩ := exists_monoidal_isCrystalComparison k
  have : (E X).IsEquivalence := (hE X).isEquivalence
  obtain ⟨t, ht⟩ := exists_trace (X := X.obj) 1
  obtain ⟨ν₀, hν₀⟩ := exists_functional_structureSheaf ht
  obtain ⟨ν, hν⟩ := exists_functional_colours hm (hE X) (hL X) p (hO X).some ν₀
  refine ⟨ν, fun V V' _ => ?_⟩
  let P := pullbackColourMap hm p
  let C := toColours hm (schemePrestack X.obj).deRham
  let N := (E X).objPreimage (C.objPreimage (P.objPreimage V))
  let i : P.obj (C.obj ((E X).obj N)) ≅ V := P.mapIso (C.mapIso ((E X).objObjPreimageIso _) ≪≫
    C.objObjPreimageIso _) ≪≫ P.objObjPreimageIso V
  have : ExactPairing (P.obj (C.obj ((E X).obj N))) (P.obj (P.objPreimage V')) :=
    exactPairingCongr i (P.objObjPreimageIso V')
  have := ExactPairing.ofFullyFaithful P (C.obj ((E X).obj N)) (P.objPreimage V')
  exact hν i (hν₀ N (holonomicComplexes_of_exactPairing hm hR X (P := P.objPreimage V')))

/-- **Poincaré duality** for sheaves with duals on the de Rham prestack of a curve, by one
functional. -/
theorem exists_traceFunctional {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {T : Prestack k} (p : T ⟶ (schemePrestack X).deRham)
    [(pullbackColourMap hm p).IsEquivalence] :
    ∃ ν : Module.Dual k (𝟙_ (ColoursQCoh hm T) ⟶ (𝟙_ (ColoursQCoh hm T))⟦(2 : ℤ)⟧),
      ∀ (V V' : ColoursQCoh hm T) [ExactPairing V V'],
        Function.Bijective fun s : 𝟙_ _ ⟶ V => ν.comp (Linear.leftComp k _ s) :=
  exists_traceFunctional_of_smooth hm
    ⟨X, SmoothOfRelativeDimension.smooth 1 X.hom, inferInstance, inferInstance⟩ p

end SatakeTheory.MainEquivalence

end
