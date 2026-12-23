/-
Extended Hessians at large constant spinors.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceFlow

/-!
# Extended Hessians at large spinors

The degree of a pair is the spectral flow from its extended Hessian to the one at a large constant
spinor without perturbation.  Here these extended Hessians are operators on the sections of the
bundle of functions, one-forms and spinors.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isSliceOperator_unperturbed`: the extended
  Hessians at large constant spinors are bounded below.
* `FurtherProofs.MonopoleKnot.SliceDatum.boundedFlow_eq_neg`: the spectral flow.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer Filter
open FarTopology.InstantonClosed
open SeibergWitten (direction contMDiff_direction imQ)
open SeibergWitten.VortexLine (massTerm inner_massTerm norm_massTerm_sq sliceSymbol_massTerm)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- At large spinors of constant length the extended Hessian is bounded below. -/
private theorem exists_forall_isSliceOperator {c : MonopoleFloer.Field D.Slice}
    (hc : D.perturbation = fun _ => c) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (h1 : ∀ p, ‖x.2 p‖ = 1) : ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ hxt : IsSmoothField (x.1, t • x.2),
      ∃ c > 0, IsSliceOperator (D.hessian hxt) (D.hessian hxt) c := by
  obtain ⟨hn, hn1⟩ := SeibergWitten.SpinorFlow.imQ_direction_mem_gaugeGroup D
  have h2 (p : D.Slice) (v : SpinorPair) :
      1 * ‖v‖ ≤ ‖massTerm (x.2 p * imQ (direction D.isLocalFrameOn D.field p)) v‖ := by
    have h3 := norm_massTerm_sq (x.2 p * imQ (direction D.isLocalFrameOn D.field p)) v
    rw [norm_mul, h1, show ‖imQ (direction D.isLocalFrameOn D.field p)‖ = 1 from hn1 p, one_mul,
      one_pow, one_mul] at h3
    exact ((one_mul _).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3.symm)).le
  obtain ⟨t₀, h⟩ := SeibergWitten.SpinorFlow.exists_forall_mul_norm_le D.isLocalFrameOn
    isCliffordSystem_sliceSymbol (contMDiff_clm_of_apply fun v => (massTerm.flip v).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hx.2 hn)) (fun _ => inner_massTerm _)
    (fun _ k v => by rw [sliceSymbol_massTerm, neg_neg]) one_pos h2
    (SeibergWitten.SpinorFlow.coeFn_zeroPart_sub_zeroPart hc hx) ‖D.zeroPart (x.1, 0)‖
  refine ⟨max t₀ 1, fun t ht hxt => ⟨1 / 2, by norm_num, (isNormalPair_of_isSymmetric
    (isSymmetric_hessian hxt) fun v => ?_).isPathBounded (by norm_num), isSmooth_hessian_path hxt,
      isSmooth_hessian_path hxt⟩⟩
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  have h3 : D.hessian hxt (D.sectionEquiv v) = D.sectionEquiv (sliceOperator
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
        D.isTame.smooth hxt v) :=
    congrArg (fun v => D.sectionEquiv (sliceOperator _ _ hxt v)) (D.sectionEquiv.symm_apply_apply v)
  have h4 := h t ((le_max_left _ _).trans ht) _ le_rfl (smoothJet D.isLocalFrameOn ⟨v, v.contMDiff⟩)
  rw [← SeibergWitten.SpinorFlow.zeroPart_smul hc hx, isZeroPart_zeroPart hxt v,
    jetValue_smoothJet] at h4
  rw [h3, D.sectionEquiv.norm_map, D.sectionEquiv.norm_map]
  have h5 (v : FrameFields D.isLocalFrameOn SpinorPair) : ‖v.toLp‖ = ‖v‖ :=
    (toLpIsometry SpinorPair D.isLocalFrameOn).norm_map v
  rw [h5, h5] at h4
  exact (mul_le_mul_of_nonneg_right (by linarith [(le_max_right _ _).trans ht])
    (norm_nonneg _)).trans h4

/-- **At large constant spinors** the extended Hessian without perturbation is bounded below. -/
theorem exists_forall_isSliceOperator_unperturbed (D : SliceDatum) : ∃ t₀ : ℝ, ∀ t ≥ t₀,
    ∀ hx : IsSmoothField ((0, fun _ => (t : ℍ[ℝ])) : MonopoleFloer.Field D.Slice),
      ∃ c > 0, IsSliceOperator (D.unperturbed.hessian hx) (D.unperturbed.hessian hx) c := by
  obtain ⟨t₀, h⟩ := exists_forall_isSliceOperator (D := D.unperturbed) (c := 0) rfl
    (x := (0, fun _ => 1)) ⟨contMDiff_const, contMDiff_const⟩ fun _ => norm_one
  refine ⟨t₀, fun t ht => ?_⟩
  have h1 : (fun _ => (t : ℍ[ℝ])) = t • fun _ : D.Slice => (1 : ℍ[ℝ]) :=
    funext fun _ => (mul_one _).symm.trans (Quaternion.coe_mul_eq_smul t 1)
  rw [h1]
  exact h t ht

/-- **The spectral flow** from the extended Hessian at a large spinor to that at a pair. -/
theorem boundedFlow_eq_neg {x y : MonopoleFloer.Field D.Slice}
    {K K' : Lp SlicePair 2 D.metric.volume →L[ℝ] Lp SlicePair 2 D.metric.volume}
    (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hK : IsExtension slicePairSymbol K (D.unperturbed.hessian hy))
    (hK' : IsExtension slicePairSymbol K' (D.hessian hx)) :
    boundedFlow D.pairs.jetValue (D.pairs.diracOperator slicePairSymbol 0) K K' =
      -boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart x)
          (D.unperturbed.zeroPart y) := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have h1 := boundedFlow_eq_of_isZeroPart
    (isSymmetric_sliceOperator _ _ hy D.unperturbed.isGradientOf_functional)
      (isSymmetric_sliceOperator _ _ hx D.isGradientOf_functional)
        (isZeroPart_zeroPart (D := D.unperturbed) hy) (isZeroPart_zeroPart hx) hK hK'
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn isFrameChange_one
  have hs := zeroPart_mem_symmOps hx
  have hs' := zeroPart_mem_symmOps (D := D.unperturbed) hy
  have h2 := boundedFlow_add hT hs hs' hs
  have h3 := boundedFlow_add hT hs hs hs
  rw [h1]
  omega

end FurtherProofs.MonopoleKnot.SliceDatum
