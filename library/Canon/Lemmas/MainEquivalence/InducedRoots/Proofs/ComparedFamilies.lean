import Canon.Lemmas.MainEquivalence.Families.Proofs.ExtendedComparisons
import Canon.Lemmas.MainEquivalence.Families.Proofs.KeptSelections
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.UniversalSourceReadings
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Structure

/-!
# Comparisons of representations with modules

Representations of the dual groups of `M` and of `G` act on modules.  Both are read at the chains of
`M`, at the positions of the modules, and compared there.  Comparisons extend to the values of the
representations, since the family of `M` has universal arrows.

## Main definitions and results

* `SatakeTheory.MainEquivalence.sourceSatakeReadings`, `inducedSatakeReadings`: the readings.
* `SatakeTheory.MainEquivalence.existsUnique_satakeValue`: comparisons of values.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} {BG BM : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S' : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hS' : PreservesValuesAndColimits (representationFamily.proj X BM)
    (automorphicFamily.proj k H' X) S')
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H') (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hA' : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- The readings of representations of the dual group of `M` with modules. -/
abbrev sourceSatakeReadings : InducedReadings (i := i) hG hM
    (indexFunctor (plainProj (satakeFamily.proj hχ' S')) ⋙ PlainOperator.toHecke) :=
  (keepsLifts_satakeValues hχ' hS' hM hL' hA').readings (sourceReadings i hG hM hA')

/-- The readings of representations of the dual group of `G` with modules. -/
abbrev inducedSatakeReadings : InducedReadings (i := i) hG hM
    (indexFunctor (plainProj (satakeFamily.proj hχ S)) ⋙ PlainOperator.toHecke) :=
  (keepsLifts_satakeValues hχ hS hG hL hA).readings (inducedReadings i hG hM hA)

theorem keepsSelections_sourceSatakeReadings :
    (sourceSatakeReadings i hS' hG hM hL' hA').KeepsSelections :=
  (keepsLifts_satakeValues hχ' hS' hM hL' hA').keepsSelections
    (ImagedReadings.keepsSelections_ofFamily _ _ _ _ _)

theorem keepsSelections_inducedSatakeReadings :
    (inducedSatakeReadings i hS hG hM hL hA).KeepsSelections :=
  (keepsLifts_satakeValues hχ hS hG hL hA).keepsSelections
    (ImagedReadings.keepsSelections_ofFamily _ _ _ _ _)

/-- The module alone has one position. -/
theorem eq_modulePosition_moduleObject (s : ℕ) (j : Fin (PlainOperator.toHecke.{u + 1}.obj
    (PlainOperator.moduleObject s)).positions) : j = ModuleOperation.modulePosition _ :=
  have : Subsingleton (Fin (PlainOperator.toHecke.{u + 1}.obj
    (PlainOperator.moduleObject s)).positions) := inferInstanceAs (Subsingleton (Fin 1))
  Subsingleton.elim _ _

/-- **Comparisons extend to the values of representations on modules.** -/
theorem existsUnique_satakeValue [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H')]
    (hH' : IsReductive k H') {T₀ : PlainOperator.{u + 1}} {s : ℕ}
    {f : T₀ ⟶ PlainOperator.moduleObject s} {x₁ y₁} {φ₁ : x₁ ⟶ y₁}
    (hφ₁ : (indexFunctor (plainProj (satakeFamily.proj hχ' S'))).IsStronglyCocartesian f φ₁)
    {x₂ y₂} {φ₂ : x₂ ⟶ y₂}
    (hφ₂ : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift f φ₂)
    (c : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs x₁ x₂) :
    ∃! d : Comparison (sourceSatakeReadings i hS' hG hM hL' hA')
      (inducedSatakeReadings i hS hG hM hL hA) moduleOutputs y₁ y₂, c.Commutes d φ₁ φ₂ :=
  Comparison.existsUnique_extend (Z := moduleOutputs)
    (ρ := operationAt (PlainOperator.toHecke.map f) (ModuleOperation.modulePosition _))
    (keepsSelections_sourceSatakeReadings i hS' hG hM hL' hA')
    (keepsSelections_inducedSatakeReadings i hS hG hM hL hA) rfl rfl
    (eq_modulePosition_moduleObject.{u} s) c (isHomLift_map_comp _ _ f φ₁)
    (.comap (readsUniversally_sourceReadings i hG hM hA' hH' rfl
      ((keepsLifts_satakeValues hχ' hS' hM hL' hA').isStronglyCocartesian hφ₁)))
    (isHomLift_map_comp _ _ f φ₂)

end SatakeTheory.MainEquivalence

end
