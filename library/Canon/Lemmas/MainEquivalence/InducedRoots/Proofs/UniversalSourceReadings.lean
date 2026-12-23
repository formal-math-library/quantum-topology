import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalFamilies
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ModulePairs
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes

/-!
# Universal readings at induced chains

Chains over an operation with the module as output are chains on the curve.  So all of them are read
together with the induced chains, and cocartesian arrows of the automorphic family over such an
operation have universal readings.

## Main result

* `SatakeTheory.MainEquivalence.readsUniversally_sourceReadings`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsTheory
  LanglandsSpectral LanglandsStatement SSet
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

/-- **Arrows of the family of `M` over an operation with the module as output have universal
readings** at the chains of `M`. -/
theorem readsUniversally_sourceReadings (hH' : IsReductive k H') {ρ : HeckeOperation.{u}}
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    {x z : ((truncation 2).obj
      (globalAutomorphicFamily χ' hχ' : SSet.{u + 1})).HomotopyCategory} {φ : x ⟶ z}
    (hφ : (indexFunctor (globalAutomorphicFamily.proj χ' hχ')).IsStronglyCocartesian ρ.hom φ) :
    (sourceReadings i hG hM hA).ReadsUniversally ρ φ := by
  refine ImagedReadings.readsUniversally_ofFamily (isPullback_globalChains χ' hχ') rfl hA
    (globalAutomorphicFamily χ' hχ').ι rfl (exists_isHomLift_of_leftFibrations hM)
    (existsUnique_factor_of_leftFibrations hM) (ModuleFibre.leftFibrations_globalPoints hM)
    (leftFibrations_globalOperations χ' hχ' hM)
    (isUniversalGlobalEdge_of_isCoCartesianEdge χ' hχ' hM hA
      (isUniversallyLeftAdjointable_push_of_reductive hH' χ' hχ' hM)) ρ ?_ ?_ hφ
  · exact fun R _ => PairedChain.isEquivalence_toFirst _ _ _ _ _ (toBase_right_ne hρ) R
  · exact fun R _ => PairedChain.isEquivalence_toFirst _ _ _ _ _
      (toBase_right_ne (ρ := Operation.identity ρ.tgt ρ.root) hρ) R

end SatakeTheory.MainEquivalence

end
