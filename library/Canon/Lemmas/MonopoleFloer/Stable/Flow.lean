/-
The flow of the extended Hessians near a nondegenerate monopole.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Opposite.ZeroPart
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Gap

/-!
# The flow near a nondegenerate monopole

The extended Hessian of a pair depends continuously on the pair and on the perturbation.  At a
nondegenerate monopole it has no kernel, so there is no spectral flow from there to the near pairs
for near perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_zeroPart_sub_le`: the part of order zero
  depends continuously on the pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_boundedFlow_eq_zero`: the flow
  near a nondegenerate monopole.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_flow_eq`: the flow between
  pairs near two monopoles.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_hasDegree`: the degree.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open FarTopology.InstantonClosed
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Quaternion Topology

noncomputable section

/-- There is no flow from an operator without kernel to the near ones. -/
theorem FarTopology.InstantonClosed.eventually_boundedFlow_eq_zero {X 𝓗 : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗}
    (hT : SpectralFlow.CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hinj : Function.Injective (perturbed j T K)) {L : ℕ → 𝓗 →L[ℝ] 𝓗} (hL : ∀ n, L n ∈ symmOps 𝓗)
    (h : ∀ η > 0, ∀ᶠ n in atTop, ‖L n - K‖ < η) :
    ∀ᶠ n in atTop, boundedFlow j T K (L n) = 0 := by
  have h1 : Tendsto L atTop (𝓝 K) := Metric.tendsto_nhds.2 fun η hη =>
    (h η hη).mono fun n hn => (dist_eq_norm _ _).trans_lt hn
  have h2 : ∀ᶠ M in 𝓝[symmOps 𝓗] K, boundedFlow j T K M = boundedFlow j T K K := by
    unfold boundedFlow
    exact SpectralFlow.CompactResolvent.eventually_segmentFlow_eq (S := perturbed j T)
      (C := symmOps 𝓗) convex_symmOps (continuous_perturbed j T).continuousOn
        (fun p hp => compactResolvent_perturbed hT hp) hK hK hinj
  exact ((tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall hL⟩).eventually h2).mono fun n hn =>
    hn.trans (boundedFlow_self hT hK)

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The part of order zero of the extended Hessian depends continuously on the pair. -/
theorem exists_norm_zeroPart_sub_le {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ y, IsSmoothField y → fieldNorm D.frame 2 (y - x) ≤ δ →
      ‖D.zeroPart y - D.zeroPart x‖ ≤ η := by
  have he := D.isLocalFrameOn
  have hdir := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨δ, hδ, h⟩ := exists_norm_sliceOperator_sub_le (he := he) D.contMDiff_field D.field_ne_zero
    D.isTame hx hη
  refine ⟨δ, hδ, fun y hy hyx => ContinuousLinearMap.opNorm_le_bound _ hη.le fun f =>
    (denseRange_toLpIsometry (he := he)).induction_on f
      (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_⟩
  have h1 := isZeroPart_zeroPart hy v
  have h2 := isZeroPart_zeroPart hx v
  rw [perturbed_apply, jetValue_smoothJet] at h1 h2
  change ‖(D.zeroPart y - D.zeroPart x) v.toLp‖ ≤ η * ‖v.toLp‖
  have h3 : (D.zeroPart y - D.zeroPart x) v.toLp = toLpIsometry SpinorPair he
      (sliceOperator hdir D.isTame.smooth hy v - sliceOperator hdir D.isTame.smooth hx v) := by
    rw [map_sub]
    refine (congrArg₂ (· - ·) (eq_sub_of_add_eq' h1) (eq_sub_of_add_eq' h2)).trans ?_
    exact sub_sub_sub_cancel_right _ _ _
  rw [h3]
  exact ((toLpIsometry SpinorPair he).norm_map _).trans_le ((h y hy hyx v).trans_eq
    (congrArg _ ((toLpIsometry SpinorPair he).norm_map v).symm))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))

include hε

/-- **The flow near a nondegenerate monopole.** If pairs tend to the monopole and the perturbations
to that of the datum, then there is no flow from the monopole to the pairs in the end. -/
theorem IsNondegenerate.eventually_boundedFlow_eq_zero {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hs : ∀ n, IsSmoothField (x' n))
    (h : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
      (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) (D.zeroPart x)
        ((D.change Q (ε n)).zeroPart (x' n)) = 0 := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  have hxs := hx.1.smooth
  refine FarTopology.InstantonClosed.eventually_boundedFlow_eq_zero
    (compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn isFrameChange_one)
      (zeroPart_mem_symmOps hxs) (injective_perturbed_zeroPart hx.1 hx.2)
        (fun n => zeroPart_mem_symmOps (D := D.change Q (ε n)) (hs n)) fun η hη => ?_
  obtain ⟨δ, hδ, h1⟩ := exists_norm_zeroPart_sub_le hxs (show 0 < η / 4 by positivity)
  filter_upwards [(h 2).eventually_le_const hδ, Q.eventually_fieldNorm_fieldDerivative_le hs hxs
    (h 2) hε (show 0 < η / 4 by positivity)] with n h2 h3
  have h4 := norm_zeroPart_perturb_sub_le
    (isTame_add D.contMDiff_field D.field_ne_zero D.isTame (Q.isTame (ε n))) (hs n)
    (show 0 ≤ η / 4 by positivity) fun v hv => by
      rw [add_sub_cancel_left]
      exact h3 v hv
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.zeroPart (x' n)) _).trans_lt ?_
  linarith [h1 _ (hs n) h2]

/-- **The flow between pairs near nondegenerate monopoles** is, in the end, that between these. -/
theorem IsNondegenerate.eventually_flow_eq {x y : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    {x' y' : ℕ → MonopoleFloer.Field D.Slice} (hxs : ∀ n, IsSmoothField (x' n))
    (hys : ∀ n, IsSmoothField (y' n))
    (hxx : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0))
    (hyy : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y' n - y)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (D.change Q (ε n)).flow (x' n) (y' n) = D.flow x y := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  filter_upwards [hx.eventually_boundedFlow_eq_zero hε hxs hxx,
    hy.eventually_boundedFlow_eq_zero hε hys hyy] with n h1 h2
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn
    isFrameChange_one
  have h3 := zeroPart_mem_symmOps (D := D.change Q (ε n)) (hxs n)
  have h4 := zeroPart_mem_symmOps (D := D.change Q (ε n)) (hys n)
  have h5 := boundedFlow_add hT (zeroPart_mem_symmOps hx.1.smooth) h3 h4
  have h6 := boundedFlow_add hT (zeroPart_mem_symmOps hx.1.smooth)
    (zeroPart_mem_symmOps hy.1.smooth) h4
  rw [h1, zero_add] at h5
  rw [h2, add_zero] at h6
  exact h5.trans h6.symm

/-- **The degree of pairs near a nondegenerate monopole** is its degree, in the end. -/
theorem IsNondegenerate.eventually_hasDegree {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hs : ∀ n, IsSmoothField (x' n))
    (h : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ k, D.HasDegree x k → (D.change Q (ε n)).HasDegree (x' n) k := by
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  filter_upwards [hx.eventually_boundedFlow_eq_zero (Q := Q) hε hs h] with n h1 k hk
  refine hk.mono fun t ht => ?_
  have h2 := boundedFlow_add (compactResolvent_diracL isCliffordSystem_sliceSymbol
    D.isLocalFrameOn isFrameChange_one) (zeroPart_mem_symmOps hx.1.smooth)
    (zeroPart_mem_symmOps (D := D.change Q (ε n)) (hs n))
    (zeroPart_mem_symmOps (D := D.unperturbed) (x := (0, fun _ => (t : ℍ[ℝ])))
      ⟨contMDiff_const, contMDiff_const⟩)
  rw [h1, zero_add] at h2
  exact h2.trans ht

end FurtherProofs.MonopoleKnot.SliceDatum
