import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PositionReadings

/-!
# Maps of modules and their readings at the chains of one group

The automorphic family is read at its own chains.  Over the module with its labels, maps in the
family are the same as their readings.

## Main results

* `SatakeTheory.MainEquivalence.readsMaps_ownReadings`: maps of modules are given by their readings.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsTheory
  LanglandsStatement SSet

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

/-- **Maps of modules are given by their readings** at the chains of the group. -/
theorem readsMaps_ownReadings {n : ℕ}
    (r : Fin (HeckeActionOperad.toFinPtd.obj (HeckeActionOperad.moduleObject.{u + 1} n)).card)
    (z y : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory) :
    (ownReadings hG hA).ReadsMaps r z y :=
  readsMaps_of_isFullInclusion (t := HeckeActionOperad.moduleObject n) (r := r) (F := 𝟭 _)
    (isPullback_globalChains χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) rfl (ModuleFibre.leftFibrations_globalPoints hG) hA _
    rfl (isFullInclusion_infinityCat_fullSubcomplex _)
    (fun s => Subsingleton.elim (α := Fin 1) s r) (fun _ _ => inferInstanceAs (𝟭 _).IsEquivalence)
    z y

end SatakeTheory.MainEquivalence

end
