import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ChainDegrees
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LiftedTuples
import Canon.Lemmas.MainEquivalence.InducedRoots.TwistedFibres
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveAdjoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.RestrictedArrows

/-!
# Universal arrows on induced chains

Let `M → G` be an integral map of reductive groups, such as the inclusion of a closed subgroup.  A
chain of modifications of bundles for `M` over the action of a colour induces one for `G`, and the
chains whose bundles differ by a given degree are an embedded part of the chains for `G` with a
reduction of their last bundle to `M`.  So an arrow on the chains for `G` that is universal to
pullback from the last bundle restricts to a universal arrow on these chains for `M`, over an open
part of the bundles for `M` where its source vanishes off them.

## Main definitions

* `MainEquivalence.twistedTuples`: bundles with a root and points, with the root multiplied with a
  line.
* `MainEquivalence.twistedLifts`: chains for `M` as chains for `G` with a reduction of their last
  bundle.

## Main results

* `MainEquivalence.isEmbeddedPart_losesDegree`: they are an embedded part.
* `MainEquivalence.exists_inducedArrow`: the restricted universal arrow.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke ModuleOperation SatakeTheory
  SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)

namespace MainEquivalence

open LeviTwist

section Twist

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L R : StackLine (bunStack X G)) (σ : Type u)

/-- Bundles with a root and a tuple of points, with the root multiplied with a line. -/
def twistedTuples : ((squareRootGerbe L).prod (pointsStack X σ)).toBasedCategory ⥤ᵇ
    ((squareRootGerbe (L.tensor (R.tensor R))).prod (pointsStack X σ)).toBasedCategory :=
  fiberProductMapFst (rootTwist L R) (squareRootGerbe (L.tensor (R.tensor R))).toFinal
    (pointsStack X σ).toFinal

/-- This is an equivalence. -/
theorem isPointEquivalence_twistedTuples : IsPointEquivalence (twistedTuples L R σ) :=
  (isPointEquivalence_rootTwist L R).fiberProductMapFst
    (squareRootGerbe (L.tensor (R.tensor R))).toFinal (pointsStack X σ).toFinal

end Twist

section Last

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (ρ : ModuleOperation.{u + 1})

/-- **Chains as induced chains with a reduction of their last bundle.** -/
abbrev twistedLifts : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
    (curveLifts i (toLastPart ρ)).toBasedCategory :=
  (twistedFibre (StackLine.Iso.refl _) ρ).comp (toCurveLifts i (toLastPart ρ))

/-- This reduction is the last bundle. -/
def twistedLiftsLast : (twistedLifts i ρ).comp (liftedLast i ρ) ⟶
    (cutTuple L (finish ρ)).comp (twistedTuples L R _) :=
  BasedCategory.whiskerLeft (twistedFibre (StackLine.Iso.refl _) ρ)
    (SatakeTheory.CoarseFunctor.invTransformation
      (eqToHom (congrArg (cutTuple _) (start_lift_toLastPart ρ).symm) ≫
        cutTupleTransport (L.tensor (R.tensor R)) (toLastPart ρ) (GlobalCut.start _)))

end Last

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ)))
  (hφ : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
  {W : FDComod.{u, u} k H₁} (hW : Module.finrank k W = 1) (w : ℤ) {n s : ℕ}
  {e : Fin (n + 1) → Fin s}

include hφ hH₁ hH₂ hW

variable (e) in
/-- **Chains whose bundles differ by a given degree are an embedded part** of the induced chains
with a reduction of their last bundle. -/
theorem isEmbeddedPart_losesDegree :
    IsEmbeddedPart ((losesDegreeι L e W w).comp (twistedLifts i _)) :=
  have := hH₁.1
  (isEmbeddedPart_of_cutOut (cutOut_losesDegree L e hW w)).comp
    ((isEmbeddedPart_of_isPointEquivalence (isPointEquivalence_twistedFibre _ _)).comp
      ⟨bijective_toCurveLifts_map_of_isIntegralHom i hφ,
        isUniversallyLeftAdjointable_toCurveLifts_of_isIntegralHom i hφ hH₁ hH₂⟩)

/-- **Universal arrows of an action restrict to induced chains**, if their source vanishes off
them at the chains whose last bundle has a reduction in an open part. -/
theorem exists_inducedArrow
    (hb : Prestack.IsUniversallyLeftAdjointable (deRhamMap (labelsLast L₂ e)))
    {T : ObjectProperty (bunStack X (hopfGroup k H₁)).obj}
    (hT : (bunStack X (hopfGroup k H₁)).IsOpenPart T) {U : ClassicalPrestack k}
    {t : U.toBasedCategory ⥤ᵇ (rootedTuples L s).toBasedCategory}
    (ht : ∀ u, T (t.obj u).fst.point) :
    ∃ ε : colourPullback (deRhamMap (labelsLast L₂ e)) ⋙
          colourPullback (deRhamMap ((fiberProductFst ((losesDegreeι L e W w).comp
            (labelsLast L e)) t).comp ((losesDegreeι L e W w).comp (inducedFibre i _)))) ≅
        colourPullback (deRhamMap (t.comp ((twistedTuples L R _).comp (inducedTuples i _)))) ⋙
          colourPullback (deRhamMap (fiberProductSnd ((losesDegreeι L e W w).comp
            (labelsLast L e)) t)),
      ∀ {M N} (u : M ⟶ (colourPullback (deRhamMap (labelsLast L₂ e))).obj N),
        (colourPullback (deRhamMap (labelsLast L₂ e))).IsUniversalArrowTo u →
        (∀ b ∈ pointsOff ((losesDegreeι L e W w).comp (twistedLifts i _)),
          IsField ((curveLifts i (toLastPart _)).p.obj b) →
            T ((liftedLast i _).obj b).fst.point → VanishesAt (toSkeleton M) b.fst) →
          (colourPullback (deRhamMap (fiberProductSnd ((losesDegreeι L e W w).comp
            (labelsLast L e)) t))).IsUniversalArrowTo ((colourPullback _).map u ≫ ε.hom.app N) := by
  obtain ⟨θ, hθ⟩ := exists_isPointEquivalence_liftedLast i (mapOperation (colourAction.{u + 1} n e))
  exact exists_partArrow hθ hb (isEmbeddedPart_losesDegree i hφ hH₁ hH₂ hW w e)
    (isPointEquivalence_twistedTuples L R _) (f := (losesDegreeι L e W w).comp (labelsLast L e))
    (BasedCategory.whiskerLeft (losesDegreeι L e W w) (twistedLiftsLast i _))
    (exists_descended_curveLifts i hH₁ hH₂)
    (hT.inverseImage ((fiberProductFst _ _).comp (squareRootGerbeProj (L.tensor (R.tensor R)))))
    (t := t) ht

end MainEquivalence

end
