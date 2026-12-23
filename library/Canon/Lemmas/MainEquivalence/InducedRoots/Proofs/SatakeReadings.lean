import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings

/-!
# Readings of representations acting on modules

The objects over the sources of a Satake map are representations with a module.  Their values in the
automorphic family are read at the chains of a group `M` that maps to `G`, for both groups.

## Main definitions and results

* `SatakeTheory.MainEquivalence.satakeValues`: the values in the automorphic family.
* `SatakeTheory.MainEquivalence.keepsLifts_satakeValues`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {BG : Prestack k} (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- **The values of representations with modules**, as Hecke colours with modules. -/
abbrev satakeValues : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory :=
  mapHo (pullback.fst _ _ ≫ pullback.fst _ S)

variable {S} (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hS hG hL hA

/-- They lie over the operators, and cocartesian arrows stay such. -/
theorem keepsLifts_satakeValues : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (indexFunctor (globalAutomorphicFamily.proj χ hχ)) PlainOperator.toHecke
    (satakeValues hχ S) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have sQ := IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) := .of_isPullback sQ hQ
  have := hA.1
  have := hq.1
  have := quasicategory_of_innerFibration (plainProj (satakeFamily.proj hχ S))
  have := quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
  exact keepsLifts_mapHo hq ((Category.assoc _ _ _).trans pullback.condition) fun he =>
    isCoCartesianEdge_fst_satakeFamily hS hG hL hA _ (hQ.isCoCartesianEdge_app_of_isPullback sQ he)

end SatakeTheory.MainEquivalence

end
