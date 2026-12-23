import Canon.Lemmas.MainEquivalence.Families.Proofs.AutomorphicRead
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.BundleColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.LabelTransports

/-!
# Base colours of sheaves on automorphic spaces are read as crystals

In the family over the sources of a Satake map, the colours of an object are sheaves on local Hecke
spaces.  The base colours are crystals on tuples of points of the curve, and they are read on
bundles with points as the pullbacks of these crystals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.satakeToColours`: the colours of the objects.
* `SatakeTheory.MainEquivalence.satakeCrystals`: base colours are read as crystals.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet InfinityCat ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre LanglandsSpectral
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

/-- **The colours of sheaves on automorphic spaces.** -/
abbrev satakeToColours : satakeFamily hχ S ⟶ localHeckeSheaves k H X :=
  (pullback.fst _ S ≫ (globalAutomorphicFamily χ hχ).ι) ≫ globalHeckeSheaves.keepColours χ hχ

include hH hS in
/-- The colours, on homotopy categories. -/
theorem keepsLifts_satakeToColours : KeepsLifts (indexFunctor (satakeFamily.proj hχ S))
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) HeckeActionOperad.algebraPart
        (mapHo (satakeToColours (hχ := hχ) (S := S))) := by
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hq := isCoCartesianFibration_satakeFamily hχ hS hG (leftFibrations_chains hH).1
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  have hl := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have := hl.1
  have := quasicategory_of_innerFibration (satakeFamily.proj hχ S)
  have := quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
  refine keepsLifts_mapHo hq ?_ fun {e} he => isCoCartesianEdge_keepColours_ι hH
    (isUniversalGlobalEdge_fst_of_reductive hH χ hχ hS he).1
  exact (Category.assoc _ _ _).trans (congrArg ((pullback.fst _ S ≫
    (globalAutomorphicFamily χ hχ).ι) ≫ ·) (correspondenceFamily.keep_proj _ _ _ _ _))

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [SSet.Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Base colours are read as crystals.** -/
def satakeCrystals : CrystalOps (satakeRead (hχ := hχ) hH hm hS) (localTuples_proj k H X) hm
    (keepsLifts_satakeToColours hH hS) :=
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  (familyColours hH (isCoCartesianFibration_satakeFamily hχ hS hG (leftFibrations_chains hH).1
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)) rfl
      (keepsLifts_satakeToColours hH hS) hm (satakeRead hH hm hS) (fun _ => rfl) (fun _ => rfl)
        fun _ => rfl).crystalOps

end SatakeTheory.MainEquivalence
