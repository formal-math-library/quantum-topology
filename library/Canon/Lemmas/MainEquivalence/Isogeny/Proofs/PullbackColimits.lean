import Canon.Lemmas.MainEquivalence.Isogeny.FamilyPullback
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits

/-!
# Colimits along an isogeny

Pullback of the automorphic family along an isogeny of reductive groups preserves small colimits
over every operator.

## Main results

* `SatakeTheory.MainEquivalence.preservesSmallColimits_isogenyFamilyPullback`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral HopfAlgebra SatakeTheory.Tori _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum H₂)] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}

/-- **Pullback along an isogeny preserves colimits** over every operator. -/
theorem preservesSmallColimits_isogenyFamilyPullback (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (hφ : DetTransfer.{u, u + 1} φ)
    (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {χ : RatioFamily.{u, u + 1} L₂}
    (hχ : IsDetRatio χ) (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (p := globalAutomorphicFamily.proj χ hχ)
      (q := globalAutomorphicFamily.proj (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))
        (isogenyFamilyPullback hφ i hχ) (isogenyFamilyPullback_proj hφ i hχ) s) := by
  have := innerFibration_globalProjection h₁ (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ)
  have hq := innerFibration_globalProjection h₂ χ hχ
  have : InnerFibration (globalAutomorphicFamily.proj χ hχ) :=
    ⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem hq.mem⟩
  have := quasicategory_fibre (globalAutomorphicFamily.proj χ hχ) s
  have := quasicategory_fibre (globalProjection χ hχ) s
  have := quasicategory_fibre (globalProjection (ratioAlong hφ i χ)
    (isDetRatio_ratioAlong hφ i hχ)) s
  have h := heckeChainFunctor_toBase hφ i hχ
  have h₃ : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (p := globalProjection χ hχ)
      (q := globalProjection (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ))
        (globalHeckePullback h) (globalHeckePullback_proj h) s) :=
    preservesSmallColimits_fibreMap_pullback _ (globalAutomorphicMap_operations h)
      (Limits.pullback.lift_snd _ _ _) s
  have h₄ := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_globalAutomorphicFamily_ι h₂ χ hχ s) h₃
  exact preservesSmallColimits_fibreMap_of_comp_ι (q := globalProjection (ratioAlong hφ i χ)
    (isDetRatio_ratioAlong hφ i hχ)) _ s h₄

end SatakeTheory.MainEquivalence

end
