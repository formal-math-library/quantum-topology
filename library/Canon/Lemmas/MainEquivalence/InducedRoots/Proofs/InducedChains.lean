import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.InducedImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences

/-!
# The chain on the curve of an induced pair

The chains for a group `M`, paired with the chains that they induce for a group `G`, are read with
chosen images.  Over an operation with the module as output they are chains for `M` on the curve.

## Main definitions and results

* `MainEquivalence.pairInclusion`: chains on the curve as pairs.
* `MainEquivalence.inducedChain`: the chain on the curve of a pair with chosen images.
* `MainEquivalence.isPointEquivalence_inducedChain`, `MainEquivalence.nonempty_inducedChain_comp`:
  an inverse.
* `MainEquivalence.inducedLast`: the last bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) (ρ : ModuleOperation.{u + 1})

/-- Chains on the curve as induced pairs. -/
abbrev pairInclusion := fibreFunctor Collage.inclLeft ModuleOperation.toOperation
  (inclLeft_comp_inducedPair i) (rootedCurveBase_exists_lift L')
  (rootedCurveBase_existsUnique_factor L') (InducedPair.exists_isHomLift (i := i) hG hM)
  (InducedPair.existsUnique_factor (i := i) hG hM) ρ

theorem exists_inducedChain :
    ∃ E : (imagedPrestack (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
        (InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.obj ρ)).toBasedCategory
          ⥤ᵇ (rootedCurveFibre L' ρ).toBasedCategory,
      IsPointEquivalence E ∧
        Nonempty (E.comp (pairInclusion i hG hM ρ) ⟶ forgetImages _ _ _ _) := by
  have h := isPointEquivalence_pairInclusion i hG hM ρ
  obtain ⟨E, ⟨α⟩⟩ := h.exists_lift (forgetImages (InducedPair.toBase i hχ hχ')
    (InducedPair.exists_isHomLift hG hM) (InducedPair.existsUnique_factor hG hM) _)
  exact ⟨E, h.of_comp_hom (isPointEquivalence_forgetImages _ _ _ _) α, ⟨α⟩⟩

/-- **The chain on the curve** of an induced pair with chosen images. -/
def inducedChain :
    (imagedPrestack (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
        (InducedPair.existsUnique_factor hG hM) (ModuleOperation.toOperation.obj ρ)).toBasedCategory
          ⥤ᵇ (rootedCurveFibre L' ρ).toBasedCategory :=
  (exists_inducedChain i hG hM ρ).choose

/-- All chains on the curve are such, and so are their maps. -/
theorem isPointEquivalence_inducedChain : IsPointEquivalence (inducedChain i hG hM ρ) :=
  (exists_inducedChain i hG hM ρ).choose_spec.1

/-- The pair of this chain is the given one. -/
theorem nonempty_inducedChain_comp :
    Nonempty ((inducedChain i hG hM ρ).comp (pairInclusion i hG hM ρ) ⟶ forgetImages _ _ _ _) :=
  (exists_inducedChain i hG hM ρ).choose_spec.2

/-- **The last bundle** of an induced pair with chosen images. -/
abbrev inducedLast :
    (imagedPrestack (InducedPair.toBase i hχ hχ') (InducedPair.exists_isHomLift hG hM)
      (InducedPair.existsUnique_factor hG hM)
        (ModuleOperation.toOperation.obj (lastPart ρ))).toBasedCategory ⥤ᵇ
          (bunStack X (hopfGroup k H')).toBasedCategory :=
  (inducedChain i hG hM (lastPart ρ)).comp
    ((forgetCurveRoots L' (lastPart ρ)).comp (cutFunctor (GlobalCut.start _)))

end MainEquivalence

end
