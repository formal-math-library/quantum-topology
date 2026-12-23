import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs

/-!
# Points of the discs of induced chains

A chain on the curve over the action of one colour has a chain on the disc of this colour, with a
point of the curve.  Along a homomorphism `M → G` the induced chain has the same point, and the same
lines of the curve on its disc.

## Main results

* `MainEquivalence.inducedFibre_comp_stepPoint`: the point of the curve.
* `MainEquivalence.pullbackClass_inducedFibre_stepPoint`: sheaves of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet
open SatakeTheory SatakeTheory.Tori SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open SatakeTheory.LocalHecke (stepPoint)

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {χ' : RatioFamily.{u, u + 1} L'} {hχ : IsDetRatio χ}
  {hχ' : IsDetRatio χ'} (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hG' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {s : ℕ} (e : Fin 1 → Fin s)

/-- **The point of the disc of an induced chain** is that of the chain. -/
theorem inducedFibre_comp_stepPoint :
    ((inducedFibre i _).comp (curveToDisc hL hG e)).comp (stepPoint hL) =
      (curveToDisc hL' hG' e).comp (stepPoint hL') := by
  refine ClassicalPrestack.ext_of_valueAt fun c => ?_
  refine (ClassicalPrestack.valueAt_comp (inducedFibre i _)
    ((curveToDisc hL hG e).comp (stepPoint hL)) c).trans ?_
  refine (congrArg _ (SatakeTheory.MainEquivalence.chainDisc_point hL hG
    ((inducedFibre i _).obj c))).trans ?_
  exact (Functor.map_id_apply _ _ _).trans
    (SatakeTheory.MainEquivalence.chainDisc_point hL' hG' c).symm

/-- **Sheaves of the curve** at the discs of induced chains. -/
theorem pullbackClass_inducedFibre_stepPoint [CharZero k]
    (l : SheafClasses (LanglandsStatement.schemeDeRham X)) :
    pullbackClass (deRhamMap ((inducedFibre i _).comp (curveToDisc hL hG e)))
        (pullbackClass (deRhamMap (stepPoint hL)) l) =
      pullbackClass (deRhamMap (curveToDisc hL' hG' e))
        (pullbackClass (deRhamMap (stepPoint hL')) l) := by
  refine (pullbackClass_deRhamMap_comp _ _ _).symm.trans ?_
  rw [inducedFibre_comp_stepPoint i hL hL' hG hG' e]
  exact pullbackClass_deRhamMap_comp _ _ _

end MainEquivalence
