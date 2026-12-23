/-
Gluing quasiconformal maps along the frontier of an open set.
-/
import Canon.Lemmas.MeasurableRiemannMapping.ChainRule
import Canon.Lemmas.MeasurableRiemannMapping.StatementBridge
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Gluing along a frontier

Let `v` be the difference of two quasiconformal maps.  Composed with truncations which vanish near
`0` and tend to the identity, `v` may be cut off outside any open set on whose frontier it
vanishes; applied to the whole plane this also shows that its derivatives vanish almost everywhere
on its zero set.  So quasiconformal maps which agree on the frontier of an open set glue, with
their derivatives, whatever the frontier.

## Main results

* `MeasurableRiemann.IsSmoothApproximation.indicator`: cutting off.
* `MeasurableRiemann.IsNormalisedQC.hasWeakWirtinger_piecewise`: gluing of weak derivatives.
* `MeasurableRiemann.exists_homeomorph_piecewise`: gluing of homeomorphisms.
* `MeasurableRiemann.IsNormalisedQC.exists_piecewise`: gluing of quasiconformal maps.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {v p q : ℂ → ℂ} {a : ℕ → ℂ → ℂ}

/-- A fixed truncation: zero on the unit disc, the identity outside the disc of radius two. -/
private def truncate (w : ℂ) : ℂ := Real.smoothTransition (normSq w - 1) • w

private theorem contDiff_truncate : ContDiff ℝ 1 truncate := by
  refine ((Real.smoothTransition.contDiff.comp ?_).smul contDiff_id)
  simp only [normSq_apply]
  exact ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)).sub
    contDiff_const

private theorem truncate_eventuallyEq_zero {w : ℂ} (hw : ‖w‖ < 1) :
    truncate =ᶠ[𝓝 w] 0 := by
  filter_upwards [(continuous_norm.tendsto w).eventually (gt_mem_nhds hw)] with x hx
  have : normSq x - 1 ≤ 0 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
  simp [truncate, Real.smoothTransition.zero_of_nonpos this]

private theorem truncate_eventuallyEq_id {w : ℂ} (hw : 2 < ‖w‖) : truncate =ᶠ[𝓝 w] id := by
  filter_upwards [(continuous_norm.tendsto w).eventually (lt_mem_nhds hw)] with x hx
  have : 1 ≤ normSq x - 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg x]
  simp [truncate, Real.smoothTransition.one_of_one_le this]

private theorem exists_truncate_bound :
    ∃ M, ∀ w, ‖wirtinger truncate w‖ ≤ M ∧ ‖wirtingerBar truncate w‖ ≤ M := by
  obtain ⟨h1, h2⟩ := continuous_wirtinger_of_contDiff contDiff_truncate
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn h2.continuousOn
  refine ⟨max (max M N) 1, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 2
  · have hw' : w ∈ closedBall (0 : ℂ) 2 := mem_closedBall_zero_iff.2 hw
    exact ⟨(hM w hw').trans (le_trans (le_max_left _ _) (le_max_left _ _)),
      (hN w hw').trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  · obtain ⟨e1, e2⟩ := wirtinger_congr (truncate_eventuallyEq_id (not_le.1 hw))
    obtain ⟨i1, i2⟩ := wirtinger_of_differentiableAt (differentiableAt_id (x := w) (𝕜 := ℂ))
    rw [e1, e2, i1, i2, deriv_id, norm_one, norm_zero]
    exact ⟨le_max_right _ _, zero_le_one.trans (le_max_right _ _)⟩

/-- The truncation at scale `1 / (n + 1)`. -/
private def truncateAt (n : ℕ) (w : ℂ) : ℂ := (n + 1 : ℝ)⁻¹ • truncate ((n + 1 : ℝ) • w)

private theorem contDiff_truncateAt (n : ℕ) : ContDiff ℝ 1 (truncateAt n) :=
  (contDiff_truncate.comp (contDiff_id.const_smul (n + 1 : ℝ))).const_smul (n + 1 : ℝ)⁻¹

private theorem wirtinger_truncateAt (n : ℕ) (w : ℂ) :
    wirtinger (truncateAt n) w = wirtinger truncate ((n + 1 : ℝ) • w) ∧
      wirtingerBar (truncateAt n) w = wirtingerBar truncate ((n + 1 : ℝ) • w) := by
  refine eq_wirtinger_of_fderiv_apply fun x => ?_
  have hd : HasFDerivAt (truncateAt n) ((n + 1 : ℝ)⁻¹ • (fderiv ℝ truncate ((n + 1 : ℝ) • w)).comp
      ((n + 1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)) w :=
    ((((contDiff_truncate.differentiable one_ne_zero) ((n + 1 : ℝ) • w)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).const_smul (n + 1 : ℝ))).const_smul (n + 1 : ℝ)⁻¹ :)
  rw [hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [inv_smul_smul₀ (by positivity), fderiv_apply_eq]

private theorem norm_truncateAt_le (n : ℕ) (w : ℂ) : ‖truncateAt n w‖ ≤ ‖w‖ := by
  rw [truncateAt, truncate, smul_comm (Real.smoothTransition _), inv_smul_smul₀ (by positivity),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

private theorem eventually_truncateAt {w : ℂ} (hw : w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, truncateAt n w = w ∧ wirtinger (truncateAt n) w = 1 ∧
      wirtingerBar (truncateAt n) w = 0 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / ‖w‖)] with n hn
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h2 : 2 < ‖(n + 1 : ℝ) • w‖ := by
    rw [div_lt_iff₀ hw0] at hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  obtain ⟨e1, e2⟩ := wirtinger_congr (truncate_eventuallyEq_id h2)
  obtain ⟨i1, i2⟩ := wirtinger_of_differentiableAt (differentiableAt_id (x := (n + 1 : ℝ) • w)
    (𝕜 := ℂ))
  refine ⟨?_, by rw [(wirtinger_truncateAt n w).1, e1, i1, deriv_id],
    by rw [(wirtinger_truncateAt n w).2, e2, i2]⟩
  rw [truncateAt, (truncate_eventuallyEq_id h2).eq_of_nhds, id_eq, inv_smul_smul₀ (by positivity)]

namespace IsSmoothApproximation

variable (H : IsSmoothApproximation a v p q) {U : Set ℂ}
include H

/-- Cutting off, with the derivatives also cut off where the function vanishes. -/
private theorem indicator_aux (hU : IsOpen U) (h0 : ∀ z ∈ frontier U, v z = 0) :
    HasWeakWirtinger (U.indicator v) ((U ∩ {z | v z ≠ 0}).indicator p)
      ((U ∩ {z | v z ≠ 0}).indicator q) := by
  have hv := H.continuous
  have hS : MeasurableSet (U ∩ {z | v z ≠ 0}) :=
    hU.measurableSet.inter (isOpen_ne_fun hv continuous_const).measurableSet
  obtain ⟨M, hM⟩ := exists_truncate_bound
  have hMn : ∀ (n : ℕ) w, ‖wirtinger (truncateAt n) w‖ ≤ M ∧
      ‖wirtingerBar (truncateAt n) w‖ ≤ M := fun n w => by
    rw [(wirtinger_truncateAt n w).1, (wirtinger_truncateAt n w).2]
    exact hM _
  have hzero : ∀ n : ℕ, truncateAt n =ᶠ[𝓝 (0 : ℂ)] 0 := fun n => by
    have h : Tendsto (fun x : ℂ => (n + 1 : ℝ) • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (n + 1 : ℝ)).tendsto (0 : ℂ)
    filter_upwards [h.eventually (truncate_eventuallyEq_zero (w := 0) (by simp))] with x hx
    have hx0 : truncate ((n + 1 : ℝ) • x) = 0 := hx
    show truncateAt n x = 0
    rw [truncateAt, hx0, smul_zero]
  have hzero' : ∀ n : ℕ, wirtinger (truncateAt n) 0 = 0 ∧ wirtingerBar (truncateAt n) 0 = 0 :=
    fun n => by
      obtain ⟨e1, e2⟩ := wirtinger_congr (hzero n)
      rw [e1, e2]
      simp [wirtinger, wirtingerBar]
  have hlhs : ∀ ψ : ℂ → ℂ, Continuous ψ → HasCompactSupport ψ → Tendsto (fun n : ℕ =>
      ∫ z, U.indicator (fun z => truncateAt n (v z)) z * ψ z) atTop
        (𝓝 (∫ z, U.indicator v z * ψ z)) := fun ψ hψ hψc => by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖v z * ψ z‖)
      (fun n => (((contDiff_truncateAt n).continuous.comp hv).aestronglyMeasurable.indicator
        hU.measurableSet).mul hψ.aestronglyMeasurable)
      ((hv.mul hψ).integrable_of_hasCompactSupport hψc.mul_left).norm
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_indicator_le_norm_self _ _).trans
        (norm_truncateAt_le n _)) (norm_nonneg _)
    · refine Tendsto.mul_const _ ?_
      by_cases hz : z ∈ U
      · simp only [indicator_of_mem hz]
        by_cases hvz : v z = 0
        · simp only [hvz, (hzero _).eq_of_nhds, Pi.zero_apply]
          exact tendsto_const_nhds
        · exact tendsto_const_nhds.congr'
            ((eventually_truncateAt hvz).mono fun n hn => hn.1.symm)
      · simp [hz]
  have hrhs : ∀ {r s : ℂ → ℂ}, (∀ K : Set ℂ, IsCompact K → MemLp r 2 (volume.restrict K)) →
      (∀ K : Set ℂ, IsCompact K → MemLp s 2 (volume.restrict K)) → ∀ φ : ℂ → ℂ, Continuous φ →
      HasCompactSupport φ → Tendsto (fun n : ℕ => ∫ z, U.indicator (fun z =>
        wirtinger (truncateAt n) (v z) * r z + wirtingerBar (truncateAt n) (v z) * conj (s z)) z *
          φ z) atTop (𝓝 (∫ z, (U ∩ {z | v z ≠ 0}).indicator r z * φ z)) :=
    fun {r s} hr hs φ hφ hc => by
      have hi := fun {f : ℂ → ℂ} (hf : ∀ K : Set ℂ, IsCompact K → MemLp f 2 (volume.restrict K)) =>
        (memLp_continuous_mul hφ hc hf).2
      have hmr := (locallyIntegrable_of_memLp_two hr).aestronglyMeasurable
      have hms := (locallyIntegrable_of_memLp_two hs).aestronglyMeasurable
      refine tendsto_integral_of_dominated_convergence
        (fun z => M * ‖φ z * r z‖ + M * ‖φ z * s z‖) (fun n => ?_)
        (((hi hr).norm.const_mul M).add ((hi hs).norm.const_mul M))
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · obtain ⟨c1, c2⟩ := continuous_wirtinger_of_contDiff (contDiff_truncateAt n)
        exact ((((c1.comp hv).aestronglyMeasurable.mul hmr).add
          ((c2.comp hv).aestronglyMeasurable.mul
            (continuous_conj.comp_aestronglyMeasurable hms))).indicator hU.measurableSet).mul
              hφ.aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul]
        refine (mul_le_mul_of_nonneg_right ((norm_indicator_le_norm_self (s := U) (fun z =>
          wirtinger (truncateAt n) (v z) * r z + wirtingerBar (truncateAt n) (v z) * conj (s z))
            z).trans (norm_add_le _ _)) (norm_nonneg _)).trans ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have := (hMn n (v z))
        nlinarith [mul_nonneg (norm_nonneg (r z)) (norm_nonneg (φ z)),
          mul_nonneg (norm_nonneg (s z)) (norm_nonneg (φ z)),
          mul_le_mul_of_nonneg_right this.1 (mul_nonneg (norm_nonneg (r z)) (norm_nonneg (φ z))),
          mul_le_mul_of_nonneg_right this.2 (mul_nonneg (norm_nonneg (s z)) (norm_nonneg (φ z)))]
      · refine Tendsto.mul_const _ ?_
        by_cases hz : z ∈ U
        · simp only [indicator_of_mem hz]
          by_cases hvz : v z = 0
          · simp [hvz, hzero']
          · refine tendsto_const_nhds.congr' ((eventually_truncateAt hvz).mono fun n hn => ?_)
            simp [hn.2.1, hn.2.2, indicator_of_mem (show z ∈ U ∩ {z | v z ≠ 0} from ⟨hz, hvz⟩)]
        · simp [hz]
  have hΨ0 : ∀ n : ℕ, ∀ z ∈ frontier U, truncateAt n =ᶠ[𝓝 (v z)] 0 := fun n z hz => by
    rw [h0 z hz]; exact hzero n
  refine ⟨fun K hK => (H.memLp_left K hK).indicator hS,
    fun K hK => (H.memLp_right K hK).indicator hS, fun φ hφ hc => ?_, fun φ hφ hc => ?_⟩
  · refine tendsto_nhds_unique (hlhs _ (contDiff_wirtinger hφ).1.continuous
      (hasCompactSupport_wirtinger hc).1) ?_
    simp only [fun n => (H.integral_indicator_comp (contDiff_truncateAt n) (hMn n) hU (hΨ0 n) hφ
      hc).1]
    exact (hrhs H.memLp_left H.memLp_right φ hφ.continuous hc).neg
  · refine tendsto_nhds_unique (hlhs _ (contDiff_wirtinger hφ).2.continuous
      (hasCompactSupport_wirtinger hc).2) ?_
    simp only [fun n => (H.integral_indicator_comp (contDiff_truncateAt n) (hMn n) hU (hΨ0 n) hφ
      hc).2]
    exact (hrhs H.memLp_right H.memLp_left φ hφ.continuous hc).neg

/-- The derivatives vanish almost everywhere on the zero set. -/
theorem ae_eq_zero_of_eq_zero : ∀ᵐ z, v z = 0 → p z = 0 ∧ q z = 0 := by
  have h := H.indicator_aux isOpen_univ (by simp)
  simp only [indicator_univ, univ_inter] at h
  obtain ⟨hp, hq⟩ := H.hasWeakWirtinger.ae_eq h
  filter_upwards [hp, hq] with z h1 h2 hz
  rw [h1, h2]
  simp [hz]

/-- **Cutting off.**  If `v` vanishes on the frontier of the open set `U`, cutting it and its
derivatives off outside `U` gives weak derivatives. -/
theorem indicator (hU : IsOpen U) (h0 : ∀ z ∈ frontier U, v z = 0) :
    HasWeakWirtinger (U.indicator v) (U.indicator p) (U.indicator q) :=
  (H.indicator_aux hU h0).congr
    (H.ae_eq_zero_of_eq_zero.mono fun z hz => by
      by_cases hzU : z ∈ U <;> by_cases hvz : v z = 0 <;> simp [hzU, hvz, hz])
    (H.ae_eq_zero_of_eq_zero.mono fun z hz => by
      by_cases hzU : z ∈ U <;> by_cases hvz : v z = 0 <;> simp [hzU, hvz, hz])

end IsSmoothApproximation

variable {k : ℝ} {F G : ℂ ≃ₜ ℂ} {U : Set ℂ} [∀ z, Decidable (z ∈ U)]

/-- **Gluing weak derivatives.**  Quasiconformal maps which agree on the frontier of an open set
glue, with their weak derivatives. -/
theorem IsNormalisedQC.hasWeakWirtinger_piecewise {r s : ℂ → ℂ} (hF : IsNormalisedQC k F)
    (hG : IsNormalisedQC k G) (h₀ : 0 ≤ k) (h₁ : k < 1) (hU : IsOpen U)
    (h0 : ∀ z ∈ frontier U, F z = G z) (hp : HasWeakWirtinger F p q)
    (hr : HasWeakWirtinger G r s) :
    HasWeakWirtinger (U.piecewise F G) (U.piecewise p r) (U.piecewise q s) := by
  obtain ⟨b, hb⟩ := hF.exists_isSmoothApproximation h₀ h₁ hp
  obtain ⟨c, hc⟩ := hG.exists_isSmoothApproximation h₀ h₁ hr
  have hi := (hb.sub hc).indicator hU fun z hz => sub_eq_zero.2 (h0 z hz)
  have e : ∀ f g : ℂ → ℂ, U.piecewise f g = fun z => g z + U.indicator (fun w => f w - g w) z :=
    fun f g => funext fun z => by by_cases hz : z ∈ U <;> simp [hz]
  have hGi : LocallyIntegrable G volume := G.continuous.locallyIntegrable
  have hdi : LocallyIntegrable (U.indicator fun w => F w - G w) volume :=
    ((show Continuous fun w => F w - G w from F.continuous.sub G.continuous)
      ).locallyIntegrable.indicator hU.measurableSet
  rw [e, e, e]
  refine ⟨fun K hK => (hr.memLp_left K hK).add (hi.memLp_left K hK),
    fun K hK => (hr.memLp_right K hK).add (hi.memLp_right K hK), fun φ hφ hφc => ?_,
    fun φ hφ hφc => ?_⟩
  · have hD := (contDiff_wirtinger hφ).1.continuous
    have hDc := (hasCompactSupport_wirtinger hφc).1
    simp only [add_mul]
    rw [integral_add (integrable_mul_test hGi hD hDc) (integrable_mul_test hdi hD hDc),
      integral_add (integrable_mul_test (locallyIntegrable_of_memLp_two hr.memLp_left)
          hφ.continuous hφc) (integrable_mul_test (locallyIntegrable_of_memLp_two hi.memLp_left)
          hφ.continuous hφc), hr.integral_left φ hφ hφc, hi.integral_left φ hφ hφc]
    ring
  · have hD := (contDiff_wirtinger hφ).2.continuous
    have hDc := (hasCompactSupport_wirtinger hφc).2
    simp only [add_mul]
    rw [integral_add (integrable_mul_test hGi hD hDc) (integrable_mul_test hdi hD hDc),
      integral_add (integrable_mul_test (locallyIntegrable_of_memLp_two hr.memLp_right)
          hφ.continuous hφc) (integrable_mul_test (locallyIntegrable_of_memLp_two hi.memLp_right)
          hφ.continuous hφc), hr.integral_right φ hφ hφc, hi.integral_right φ hφ hφc]
    ring

/-- Two homeomorphisms which agree on the frontier of an open set and on its image glue. -/
theorem exists_homeomorph_piecewise (F G : ℂ ≃ₜ ℂ) (h0 : ∀ z ∈ frontier U, F z = G z)
    (himg : F '' U = G '' U) : ∃ H : ℂ ≃ₜ ℂ, ⇑H = U.piecewise F G := by
  set V := F '' U with hV
  have : ∀ w, Decidable (w ∈ V) := Classical.decPred _
  have hmF : ∀ z, F z ∈ V ↔ z ∈ U := fun z => F.injective.mem_set_image
  have hmG : ∀ z, G z ∈ V ↔ z ∈ U := fun z => by rw [himg]; exact G.injective.mem_set_image
  refine ⟨
    { toFun := U.piecewise F G
      invFun := V.piecewise F.symm G.symm
      left_inv := fun z => ?_
      right_inv := fun w => ?_
      continuous_toFun := continuous_piecewise h0 F.continuous.continuousOn
        G.continuous.continuousOn
      continuous_invFun := continuous_piecewise ?_
        F.symm.continuous.continuousOn G.symm.continuous.continuousOn }, rfl⟩
  · by_cases hz : z ∈ U
    · simp [hz, hmF]
    · simp [hz, hmG]
  · by_cases hw : w ∈ V
    · obtain ⟨z, hz, rfl⟩ := hw
      simp [hz, hmF]
    · have hz : G.symm w ∉ U := fun h => hw (by simpa using (hmG (G.symm w)).2 h)
      simp [hw, hz]
  · intro w hw
    rw [hV, ← F.image_frontier] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [F.symm_apply_apply, h0 z hz, G.symm_apply_apply]

/-- **Gluing quasiconformal maps.**  Two normalised quasiconformal maps which agree on the
frontier of an open set and on its image glue to one. -/
theorem IsNormalisedQC.exists_piecewise (hF : IsNormalisedQC k F) (hG : IsNormalisedQC k G)
    (h₀ : 0 ≤ k) (h₁ : k < 1) (hU : IsOpen U) (h0 : ∀ z ∈ frontier U, F z = G z)
    (himg : F '' U = G '' U) :
    ∃ H : ℂ ≃ₜ ℂ, IsNormalisedQC k H ∧ ⇑H = U.piecewise F G := by
  obtain ⟨H, hH⟩ := exists_homeomorph_piecewise F G h0 himg
  obtain ⟨μ, p, hμm, hμb, hp⟩ := hF.exists_coefficient
  obtain ⟨ν, r, hνm, hνb, hr⟩ := hG.exists_coefficient
  refine ⟨H, ⟨?_, ?_, U.piecewise μ ν, U.piecewise p r,
    hμm.restrict.piecewise hU.measurableSet hνm.restrict, ?_, ?_⟩, hH⟩
  · simp [hH, piecewise, hF.map_zero, hG.map_zero]
  · simp [hH, piecewise, hF.map_one, hG.map_one]
  · filter_upwards [hμb, hνb] with z h1 h2
    by_cases hz : z ∈ U <;> simp [hz, h1, h2]
  · rw [hH]
    refine (hF.hasWeakWirtinger_piecewise hG h₀ h₁ hU h0 hp hr).congr (EventuallyEq.refl _ _)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ U <;> simp [hz]

end MeasurableRiemann
