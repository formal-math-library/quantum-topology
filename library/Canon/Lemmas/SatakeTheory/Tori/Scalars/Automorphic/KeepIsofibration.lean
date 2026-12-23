import Canon.Lemmas.LanglandsTheory.Tori.SatakeSourceFibration
import Canon.Lemmas.SatakeTheory.Tori.FibrewiseIsofibration

/-!
# Restriction to colours is an isofibration

Objects of the automorphic family may be changed by an equivalence to have given equivalent colours:
the restriction to colours is an isofibration over the operators of Hecke actions.

## Main results

* `SatakeTheory.isIsofibration_keepColours`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands LanglandsSpectral LanglandsTheory

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)

/-- **Restriction to colours is an isofibration** over the operators. -/
theorem isIsofibration_keepColours (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    InfinityCat.IsIsofibration (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ)) :=
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  have hB := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  isIsofibration_of_fibres (pullback.lift_snd _ _ _) hA
    (hB.of_isPullback (IsPullback.of_hasPullback _ _))
    (isCoCartesianEdge_lift (globalAutomorphicFamily.keepColours_proj χ hχ) hB
      (isLocallyCoCartesianEdge_keepColours χ hχ))
    (isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL)

end SatakeTheory
