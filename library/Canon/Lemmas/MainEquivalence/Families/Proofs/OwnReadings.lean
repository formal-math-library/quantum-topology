import Canon.Lemmas.MainEquivalence.Families.Proofs.CocartesianReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalFamilies
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes

/-!
# Readings of the automorphic family at its own chains

The cocartesian arrows of the automorphic family have universal readings at all chains with chosen
images.  Over an operation by which no Hecke colour acts they are read as strongly cocartesian
arrows.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ownReadings`: the readings.
* `SatakeTheory.MainEquivalence.readsUniversally_ownReadings`: they are universal.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_ownReadings`: no Hecke colour acts.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement SSet SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

/-- **The readings of the automorphic family** at its own chains. -/
def ownReadings : ImagedReadings (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (indexFunctor (globalAutomorphicFamily.proj χ hχ)) :=
  .ofFamily (F := 𝟭 _) (isPullback_globalChains χ hχ) rfl hA (globalAutomorphicFamily χ hχ).ι rfl

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {x z : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
  {φ : x ⟶ z}

include hH

/-- **Cocartesian arrows have universal readings.** -/
theorem readsUniversally_ownReadings {ρ : HeckeOperation.{u}}
    (hφ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian ρ.hom φ) :
    (ownReadings hG hA).ReadsUniversally ρ φ :=
  ImagedReadings.readsUniversally_ofFamily (F := 𝟭 _) (isPullback_globalChains χ hχ) rfl hA
    (globalAutomorphicFamily χ hχ).ι rfl (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (leftFibrations_globalPoints hG)
    (leftFibrations_globalOperations χ hχ hG)
    (isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hA
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG)) ρ
    (fun _ _ => inferInstanceAs (𝟭 _).IsEquivalence)
    (fun _ _ => inferInstanceAs (𝟭 _).IsEquivalence) hφ

/-- **Over an operation by which no Hecke colour acts** cocartesian arrows are read as strongly
cocartesian arrows. -/
theorem isStronglyCocartesian_ownReadings {Y Y' : HeckeActionOperad.{u + 1}} {f : Y ⟶ Y'}
    (hf : IsIdle (mapOperation f))
    (hφ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian f φ) (hx hz h) :
    let ρ : HeckeOperation.{u} := operationAt f (ModuleOperation.modulePosition Y')
    (imagedIndex _ _ ρ).IsStronglyCocartesian ((RootTuple.part ρ).map (RootTuple.operation ρ))
      (((ownReadings hG hA).read ρ).map (⟨RootTuple.operation ρ, φ, h⟩ :
        (⟨_, x, hx⟩ : BaseChange _ _) ⟶ ⟨_, z, hz⟩)) :=
  (readsUniversally_ownReadings hG hA hH (ρ := operationAt f _) hφ).isStronglyCocartesian
    (isEquivalence_pullImaged _ (objectsCorrespond_of_isIdle hG hf rfl rfl _ rfl)) hx hz h

end SatakeTheory.MainEquivalence

end
