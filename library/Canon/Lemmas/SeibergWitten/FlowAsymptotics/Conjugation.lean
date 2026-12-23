/-
The spectral flow up to a field of isometries, and parts of order zero.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.FlowBound

/-!
# Flows up to a field of isometries

A field of isometries of the values of sections carries operators of Dirac type to each other.  The
spectral flow to the transform of an operator is the flow to the operator plus the flow of the
field.  Parts of order zero are bounded pointwise if they are on smooth sections.

## Main results

* `SeibergWitten.FlowAsymptotics.ae_norm_apply_sub_le`: pointwise bounds on smooth sections.
* `SeibergWitten.FlowAsymptotics.boundedFlow_add_gaugeFlow`: the flow.
* `FurtherProofs.MonopoleKnot.IsZeroPart.gaugeIsometry_perturbed`: the part of order zero of the
  transform of an operator.
-/

open Set Filter MeasureTheory Manifold Module
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot SpectralFlow
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {σ : Fin 3 → F →L[ℝ] F}

/-- A pointwise bound of a bounded operator on smooth sections holds on square integrable ones. -/
theorem ae_norm_apply_sub_le {P : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    {B : M → F →L[ℝ] F} {g : M → ℝ}
    (h : ∀ v : FrameFields he F, ∀ᵐ y ∂frameVolume e, ‖P v.toLp y - B y (v y)‖ ≤ g y * ‖v y‖)
    (f : Lp F 2 (frameVolume e)) : ∀ᵐ y ∂frameVolume e, ‖P f y - B y (f y)‖ ≤ g y * ‖f y‖ := by
  obtain ⟨x, hx, hxf⟩ := mem_closure_iff_seq_limit.1 (denseRange_toLpIsometry (he := he) f)
  choose v hv using hx
  obtain rfl : x = fun n => (v n).toLp := funext fun n => (hv n).symm
  obtain ⟨i, hi, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hxf).exists_seq_tendsto_ae
  obtain ⟨j, hj, h2⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((P.continuous.tendsto f).comp (hxf.comp hi.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h1, h2, ae_all_iff.2 fun n => h (v n), ae_all_iff.2 fun n => coeFn_toLp (v n)]
    with y h1 h2 h3 h4
  have h5 := h1.comp hj.tendsto_atTop
  refine le_of_tendsto_of_tendsto' (h2.sub (((B y).continuous.tendsto _).comp h5)).norm
    (h5.norm.const_mul (g y)) fun n => ?_
  simp only [Function.comp_apply, h4]
  exact h3 _

/-- **The flow up to a field of isometries.** -/
theorem boundedFlow_add_gaugeFlow (hσ : IsCliffordSystem σ)
    {Z₀ T : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} (hZ₀ : Z₀ ∈ symmOps _)
    (hT : T ∈ symmOps _) {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G') :
    boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z₀ T +
        gaugeFlow he isFrameChange_one hG =
      boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z₀
        (gaugeTerm he isFrameChange_one hG + conjOp (gaugeIsometry he hG) T) := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := I) (M := M))
  have hi := intertwines_fieldIsometry hσ he isFrameChange_one hG
  have s2 : gaugeTerm he isFrameChange_one hG + conjOp (gaugeIsometry he hG) T ∈
      symmOps (Lp F 2 (frameVolume e)) :=
    add_mem_symmOps (hi.mem_symmOps hcr hcr) (conjOp_mem_symmOps _ hT)
  have h1 := boundedFlow_eq_neg_of_intertwines hcr hi s2 hT rfl
  have h2 := boundedFlow_add hcr hZ₀ s2 hT
  have h3 : gaugeFlow he isFrameChange_one hG = boundedFlow (SeibergWitten.jetValue he F)
    (diracL he σ _ isFrameChange_one) 0 (gaugeTerm he isFrameChange_one hG) := rfl
  rw [← h2, h1, h3, neg_add_cancel_right]

/-- The part of order zero of the transform of an operator. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsZeroPart.gaugeIsometry_perturbed
    (hσ : IsCliffordSystem σ)
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} {D : End ℝ (FrameFields he F)}
    (hZ : IsZeroPart σ Z D) {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G')
    (v : FrameFields he F) : gaugeIsometry he hG (perturbed (SeibergWitten.jetValue he F)
      (diracL he σ _ isFrameChange_one) (gaugeTerm he isFrameChange_one hG +
        conjOp (gaugeIsometry he hG) Z) (smoothJet he ⟨v, v.contMDiff⟩)) =
      (D (.mk he (fun y => G y (v y)) (hG.smooth.clm_apply v.contMDiff))).toLp := by
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := I) (M := M))
  have hi := intertwines_fieldIsometry hσ he isFrameChange_one hG
  set w : FrameFields he F := .mk he (fun y => G y (v y)) (hG.smooth.clm_apply v.contMDiff)
  have hw : gaugeIsometry he hG v.toLp = w.toLp := Lp.ext <| by
    filter_upwards [coeFn_gaugeIsometry he hG v.toLp, coeFn_toLp v, coeFn_toLp w] with y h1 h2 h3
    rw [h1, h2, h3]
    rfl
  obtain ⟨a, a1, a2⟩ := hi.map (smoothJet he ⟨v, v.contMDiff⟩)
  rw [jetValue_smoothJet, hw, ← jetValue_smoothJet] at a1
  obtain rfl := hcr.injective a1
  have a3 := hZ w
  rw [perturbed_apply, jetValue_smoothJet, a2, jetValue_smoothJet, ← hw] at a3
  rw [← a3, perturbed_apply, jetValue_smoothJet, _root_.add_apply, conjOp_apply, map_add, map_add,
    map_add, LinearIsometryEquiv.apply_symm_apply, add_assoc]

/-- The parts of order zero of close operators are close. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsZeroPart.norm_sub_le
    {Z Z' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    {D D' : End ℝ (FrameFields he F)} (hZ : IsZeroPart σ Z D) (hZ' : IsZeroPart σ Z' D') {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ v, ‖D v - D' v‖ ≤ K * ‖v‖) : ‖Z - Z'‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun f => ?_
  refine (denseRange_toLpIsometry (he := he)).induction_on f (isClosed_le
    (Z - Z').continuous.norm (continuous_const.mul continuous_norm)) fun v => ?_
  have h1 := hZ v
  have h2 := hZ' v
  rw [perturbed_apply, jetValue_smoothJet] at h1 h2
  have h3 : (Z - Z') (toLpIsometry F he v) = toLpIsometry F he (D v - D' v) := by
    rw [map_sub]
    show Z v.toLp - Z' v.toLp = (D v).toLp - (D' v).toLp
    rw [← h1, ← h2]
    abel
  rw [h3, LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact h v

/-- The part of order zero of a system is bounded by its term of order zero. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsZeroPart.ae_norm_apply_le
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    {D : End ℝ (FrameFields he F)} (hZ : IsZeroPart σ Z D) {X : M → F →L[ℝ] F}
    (hD : ∀ v, ⇑(D v) = systemApply σ X e ⇑v) {g : M → ℝ}
    (hg : ∀ y v, ‖X y v - halfDivergence he σ (fun _ => 1) y v‖ ≤ g y * ‖v‖)
    (f : Lp F 2 (frameVolume e)) : ∀ᵐ y ∂frameVolume e, ‖Z f y‖ ≤ g y * ‖f y‖ := by
  suffices h : ∀ᵐ y ∂frameVolume e, ‖Z f y - (0 : F →L[ℝ] F) (f y)‖ ≤ g y * ‖f y‖ by
    simpa using h
  refine ae_norm_apply_sub_le (he := he) (B := fun _ => 0) (fun v => ?_) f
  have h1 := hZ v
  rw [perturbed_apply, jetValue_smoothJet, ← eq_sub_iff_add_eq'] at h1
  filter_upwards [Lp.coeFn_sub (D v).toLp (diracL he σ _ isFrameChange_one
      (smoothJet he ⟨v, v.contMDiff⟩)), coeFn_toLp (D v),
    coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one ⟨v, v.contMDiff⟩] with y h2 h3 h4
  have h5 : (D v) y - diracFun he σ (fun _ => 1) v y =
      X y (v y) - halfDivergence he σ (fun _ => 1) y (v y) := by
    rw [hD]
    simp [diracFun, diracAt_apply, systemApply, Matrix.one_apply]
  rw [_root_.zero_apply, sub_zero, h1, h2, Pi.sub_apply, h3, h4, h5]
  exact hg y (v y)

end SeibergWitten.FlowAsymptotics
