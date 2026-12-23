import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges
import Canon.Lemmas.SatakeTheory.Existence.ChainPointLifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.CartesianLifts
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.ChainLifts

/-!
# Backward lifts of the automorphic spaces

Where the chains over two operations correspond over reduced algebras, the points of the automorphic
spaces are lifted backwards.

## Main results

* `SatakeTheory.liftsBackwardsAlong_objectsCorrespond`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **The global spaces lift backwards along maps of operations along which objects correspond.** -/
theorem liftsBackwardsAlong_objectsCorrespond :
    LiftsBackwardsAlong (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      fun f => ObjectsCorrespond χ hχ hG f.hom := by
  refine LiftsBackwardsAlong.pullback (liftsBackwardsAlong_of_isPullback
    (c := globalAutomorphicPoints.toChains χ hχ) (p := HeckeChain.toBase χ hχ) ?_
      fun f R hf hR y hy => ?_) (toAnimated k)
  · have e : lift (globalAutomorphicPoints.toOperation χ hχ)
        (globalAutomorphicPoints.toAlgebras χ hχ) = (globalAutomorphicPoints χ hχ).hom :=
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
    rw [e]
    exact IsPullback.of_hasPullback _ _
  · exact exists_isStronglyCartesian_of_isEquivalence (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) f.hom R (hf R hR) y (congrArg Prod.fst hy)
      (congrArg Prod.snd hy)

end SatakeTheory

end
