/-
The Hopf density of a critical map of the sphere of small entropy is small.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalJet
import Canon.Lemmas.Riemannian.Surgery.Width.HopfCritical
import Canon.Lemmas.Riemannian.Surgery.Width.SphereGlue

/-!
# The Hopf density of a critical map of the sphere

At a critical map of the sphere the integrated Bochner inequality bounds the weighted defects on
the disc of radius two of each chart, so the Hopf density is small on the unit discs of both.  Its
size is that of a density of area, so it is small on the whole sphere at a critical map of small
entropy.

## Main results

* `Riemannian.Width.norm_jetHopf_inv`: the Hopf density in the other chart.
* `Riemannian.Width.exists_hopf_critical`: the Hopf density is small.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {f g : ℂ → E} {P Q : ℂ → ℂ →L[ℝ] E} {K : Set E} {ε : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The Hopf density changes like a density of area. -/
theorem norm_jetHopf_inv {x : E} (hs : ∀ u v, G x u v = G x v u) {w : ℂ} {p p' : ℂ →L[ℝ] E}
    (h : ∀ u, p' u = p (u * -w ^ 2)) :
    ‖jetHopf G x p'‖ = normSq (-w ^ 2) * ‖jetHopf G x p‖ := by
  obtain ⟨h1, hI⟩ := first_one_I h
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (normSq_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [jetHopf, h1, hI, normSq_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
    hs (p I) (p 1)]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
variable [NormedSpace ℝ E] in
/-- The two charts play symmetric roles. -/
theorem IsCriticalMap.symm {G' : E → E →L[ℝ] E →L[ℝ] ℝ} {f' g' : ℂ → E}
    {P' Q' : ℂ → ℂ →L[ℝ] E} (h : IsCriticalMap G' K ε f' g' P' Q') :
    IsCriticalMap G' K ε g' f' Q' P' := by
  obtain ⟨u, v, huv, hu, hv⟩ := h.exists_approx
  refine ⟨⟨v, u, fun k => ⟨(huv k).2.1, (huv k).1, (huv k).2.2.2.1, (huv k).2.2.1, fun z hz => ?_⟩,
    hv, hu⟩, fun z => (h.mem z).symm, fun z hz => ?_, h.critical_inv, h.critical⟩
  · rw [(huv k).2.2.2.2 z⁻¹ (inv_ne_zero hz), inv_inv]
  · rw [h.eq_inv z⁻¹ (inv_ne_zero hz), inv_inv]

/-- The continuity, measurability, integrability and the change of charts at a critical map. -/
theorem IsCriticalMap.chart_facts (h : IsCriticalMap G K ε f g P Q) (hG : IsMetricOn G univ)
    (hK : IsCompact K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Continuous f ∧ AEStronglyMeasurable P volume ∧
      Integrable (fun z => roundDensity z * perturb (1 + ε) (jetEnergy G z (f z) (P z))) ∧
      ∀ᵐ z, ∀ x, P z x = Q z⁻¹ (x * -z⁻¹ ^ 2) := by
  obtain ⟨u, v, huv, hu, hv⟩ := h.exists_approx
  have hfc : Continuous f := hu.tendstoUniformly.continuous
    (Eventually.of_forall fun k => (huv k).1.continuous).frequently
  obtain ⟨c, L, hB⟩ := exists_isBoundedForm isOpen_univ hK (subset_univ K)
    (hG.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)) (fun x _ => hG.symm x)
    fun x _ => hG.pos x (mem_univ x)
  refine ⟨hfc, hu.aestronglyMeasurable, ?_, ?_⟩
  · obtain ⟨m, hm, -, -, hgP⟩ := hu.exists_majorant
    have hem :=
      (continuous_jetHopf_terms hG hε (z := fun j : ℂ × E × (ℂ →L[ℝ] E) => j.1) continuous_fst
        continuous_snd.fst continuous_snd.snd).1.comp_aestronglyMeasurable
        (aestronglyMeasurable_id.prodMk (hfc.aestronglyMeasurable.prodMk hu.aestronglyMeasurable))
    simp only [id_eq] at hem
    have hc : Continuous fun x : ℝ => perturb (1 + ε) x := by
      unfold perturb
      exact (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
        fun _ => Or.inr (by linarith)).sub continuous_const).div_const _
    refine (hm.const_mul ((1 + L) ^ 2)).mono'
      (continuous_roundDensity.aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable hem)) ?_
    filter_upwards [hgP] with z hz
    simp only [Real.norm_eq_abs, jetEnergy]
    exact (hB.abs_perturbedDensity_le (roundDensity_pos z) hε hε1 (h.mem z).1
      (derivPair (P z))).trans (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  · filter_upwards [hu.ae_tendsto, ae_comp_inv hv.ae_tendsto, ae_ne_zero] with z hz hz' hz0 x
    have hw : z⁻¹ ≠ 0 := inv_ne_zero hz0
    refine tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto _).comp hz)
      ((((ContinuousLinearMap.apply ℝ E (x * -z⁻¹ ^ 2)).continuous.tendsto _).comp hz').congr
        fun n => ?_)
    have h1 := (isJetInverse_of_eq ((huv n).2.1.of_le (WithTop.coe_le_coe.2 le_top))
      (huv n).2.2.2.2 hw).first x
    rw [inv_inv] at h1
    exact h1.symm

/-- The hypotheses on a critical map hold in the chart at infinity. -/
theorem IsCriticalMap.transfer (h : IsCriticalMap G K ε f g P Q) (hG : IsMetricOn G univ)
    (hK : IsCompact K) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hent : Integrable (entropyDensity G ε f P))
    {K₀ : ℝ} (hκ : ∀ᵐ z, |jetCurvature G (f z) (P z)| ≤
      K₀ * (roundDensity z * jetEnergy G z (f z) (P z)) ^ 2) :
    limitEnergy G ε g Q = limitEnergy G ε f P ∧ Integrable (entropyDensity G ε g Q) ∧
      limitEntropy G ε g Q = limitEntropy G ε f P ∧
      ∀ᵐ z, |jetCurvature G (g z) (Q z)| ≤
        K₀ * (roundDensity z * jetEnergy G z (g z) (Q z)) ^ 2 := by
  obtain ⟨-, -, -, hrel⟩ := h.symm.chart_facts hG hK hε hε1
  have he : ∀ᵐ z, jetEnergy G z (g z) (Q z) = jetEnergy G z⁻¹ (f z⁻¹) (P z⁻¹) := by
    filter_upwards [hrel, ae_ne_zero] with z hz hz0
    rw [h.symm.eq_inv z hz0]
    have := jetEnergy_inv (G := G) (w := z⁻¹) (hG.symm (f z⁻¹)) (inv_ne_zero hz0) hz
    rwa [inv_inv] at this
  have hae : ∀ F : ℝ → ℝ, (fun z => roundDensity z * F (jetEnergy G z (g z) (Q z))) =ᵐ[volume]
      fun z => roundDensity z * (fun w => F (jetEnergy G w (f w) (P w))) z⁻¹ := fun F =>
    he.mono fun z hz => by simp only [hz]
  have hent' : limitEntropy G ε g Q = limitEntropy G ε f P := by
    rw [limitEntropy, limitEntropy, (limitEnergy_eq_jet (f := g) (P := Q)).2,
      (limitEnergy_eq_jet (f := f) (P := P)).2, integral_congr_ae (hae _)]
    exact integral_roundDensity_mul_comp_inv
      fun w => perturbDeriv (1 + ε) (jetEnergy G w (f w) (P w))
  refine ⟨?_, ?_, hent', ?_⟩
  · rw [(limitEnergy_eq_jet (f := g) (P := Q)).1, (limitEnergy_eq_jet (f := f) (P := P)).1,
      integral_congr_ae (hae (perturb (1 + ε)))]
    exact integral_roundDensity_mul_comp_inv fun w => perturb (1 + ε) (jetEnergy G w (f w) (P w))
  · rw [(limitEnergy_eq_jet (f := g) (P := Q)).2]
    rw [(limitEnergy_eq_jet (f := f) (P := P)).2] at hent
    exact (integrable_roundDensity_mul_comp_inv hent).congr (hae (perturbDeriv (1 + ε))).symm
  · filter_upwards [hrel, he, ae_comp_inv hκ, ae_ne_zero] with z hz hze hzκ hz0
    have hr := roundDensity_inv_sq (inv_ne_zero hz0)
    rw [inv_inv] at hr
    rw [hze, h.symm.eq_inv z hz0, jetCurvature_inv hG (mem_univ _) hz, abs_mul,
      abs_of_nonneg (sq_nonneg _), hr]
    refine (mul_le_mul_of_nonneg_left hzκ (sq_nonneg _)).trans_eq ?_
    ring

/-- **The Hopf density of a critical map of small entropy is small.** -/
theorem exists_hopf_critical {η : ℝ} (hη : 0 < η) (Λ K₀ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (K : Set E) (ε : ℝ)
      (f g : ℂ → E) (P Q : ℂ → ℂ →L[ℝ] E), IsMetricOn G univ → IsCompact K →
      IsCriticalMap G K ε f g P Q → 0 < ε → ε ≤ θ → limitEnergy G ε f P ≤ Λ →
      Integrable (entropyDensity G ε f P) → ε * limitEntropy G ε f P ≤ θ →
      (∀ᵐ z, |jetCurvature G (f z) (P z)| ≤
        K₀ * (roundDensity z * jetEnergy G z (f z) (P z)) ^ 2) →
      Integrable (fun z => jetHopf G (f z) (P z)) ∧ ∫ z, ‖jetHopf G (f z) (P z)‖ ≤ η := by
  set I₀ := ∫ z, roundDensity z
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun z => (roundDensity_pos z).le
  set Λ' := max Λ 0
  set K₀' := max K₀ 0
  have hΛ' : 0 ≤ Λ' := le_max_right _ _
  have hK₀' : 0 ≤ K₀' := le_max_right _ _
  obtain ⟨θ, hθ, -, hsmall⟩ := exists_hopf_small_of_jetLimit (E := E) (half_pos hη) Λ
    (8 * K₀' * (4 * Λ' + I₀))
  refine ⟨min θ (1 / 8), lt_min hθ (by norm_num), min_le_right _ _,
    fun G K ε f g P Q hG hK hcm hε hεθ hΛ hent hentθ hκ => ?_⟩
  have hε8 : ε ≤ 1 / 8 := hεθ.trans (min_le_right _ _)
  have key : ∀ (f g : ℂ → E) (P Q : ℂ → ℂ →L[ℝ] E), IsCriticalMap G K ε f g P Q →
      limitEnergy G ε f P ≤ Λ → Integrable (entropyDensity G ε f P) →
      ε * limitEntropy G ε f P ≤ min θ (1 / 8) →
      (∀ᵐ z, |jetCurvature G (f z) (P z)| ≤
        K₀ * (roundDensity z * jetEnergy G z (f z) (P z)) ^ 2) →
      ∫ z in closedBall (0 : ℂ) 1, ‖jetHopf G (f z) (P z)‖ ≤ η / 2 := by
    intro f g P Q hcm hΛ hent hentθ hκ
    obtain ⟨hfc, hPm, hpi, -⟩ := hcm.chart_facts hG hK hε.le (by linarith)
    obtain ⟨u, v, huv, hu, hv⟩ := hcm.exists_approx
    obtain ⟨a, H, ha, haH⟩ := hcm.exists_jetLimit hG hK hε.le (by linarith) 4
    obtain ⟨b, H', hb, hbH⟩ := hcm.exists_jetLimit_inv hG hK hε.le (by linarith) 2⁻¹
    obtain ⟨w, w', hw⟩ := exists_isSphereJetLimit one_le_two (by norm_num; exact ha) hb hcm.eq_inv
    have hed := isEnergyDensities_of_tendsto hG
      (fun n => (huv n).2.1.of_le (WithTop.coe_le_coe.2 le_top)) (fun n => (huv n).2.2.2.2)
      hcm.eq_inv hu.ae_tendsto hv.ae_tendsto 2
    have hτ : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 2), tensionSq G (f z) (P z) (H z) ≤
        4 * ε ^ 2 * defectSq G z (f z) (P z) (H z) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num))
        (haH.mono fun z hz => hz.2)
    obtain ⟨-, hκi, hdef⟩ := hw.integral_defect_le (δ := 1) hG hed (by linarith : ε ≤ 1)
      (ε := ε) (by nlinarith) one_pos hτ (hbH.mono fun z hz => hz.2)
    obtain ⟨hwi, hκle⟩ := hw.integral_defect_le_mul_energy hG hed (by linarith : ε ≤ 1) hε.le
      one_pos le_rfl hK₀' (hκ.mono fun z hz => by
        have hr := roundDensity_pos z
        rw [abs_div, abs_of_pos (pow_pos hr 2), div_le_iff₀ (pow_pos hr 2)]
        refine hz.trans ?_
        rw [mul_pow, mul_comm (roundDensity z ^ 2), ← mul_assoc]
        gcongr
        exact le_max_left _ _) hκi
    have hbound : ∫ z, roundDensity z * (1 + 2 * jetEnergy G z (f z) (P z)) ^ (1 + ε) ≤
        4 * Λ' + I₀ := by
      have hsplit : (fun z => roundDensity z * (1 + 2 * jetEnergy G z (f z) (P z)) ^ (1 + ε)) =
          fun z => 2 * (1 + ε) * (roundDensity z *
            perturb (1 + ε) (jetEnergy G z (f z) (P z))) + roundDensity z := funext fun z => by
        have : 1 + ε ≠ 0 := by linarith
        simp only [perturb]
        field_simp
        ring
      rw [hsplit, integral_add (hpi.const_mul _) integrable_roundDensity, integral_const_mul,
        ← (limitEnergy_eq_jet (G := G) (f := f) (P := P)).1]
      refine add_le_add ?_ le_rfl
      have h1 : limitEnergy G ε f P ≤ Λ' := hΛ.trans (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * (1 + ε))]
    have h0 : 0 ≤ ∫ z, roundDensity z *
        ((jetEnergy G z (f z) (P z) + 1) ^ (ε - 1) * jetEnergy G z (f z) (P z)) :=
      integral_nonneg fun z => mul_nonneg (roundDensity_pos z).le (mul_nonneg
        (Real.rpow_nonneg (by linarith [IsMetricOn.jetEnergy_nonneg hG z (f z) (P z)]) _)
        (IsMetricOn.jetEnergy_nonneg hG _ _ _))
    refine hsmall G ε f P hG hε (hεθ.trans (min_le_left _ _)) hfc hPm hpi hΛ hent
      (hentθ.trans (min_le_left _ _)) (fun ξ hξ hξc => hcm.critical ξ
        (IsSphereMap.of_hasCompactSupport hξ hξc))
      (fun R => let ⟨v, H, h, _⟩ := hcm.exists_jetLimit hG hK hε.le (by linarith) R; ⟨v, H, h⟩)
      a H 1 (ha.mono (by norm_num)) one_pos le_rfl hτ ?_
    rw [le_div_iff₀ hε]
    have hdef' : 0 ≤ ∫ z in ball (0 : ℂ) 2⁻¹, (jetEnergy G z (g z) (Q z) + 1) ^ (ε - 1) *
        (defectSq G z (g z) (Q z) (H' z) / roundDensity z) :=
      integral_nonneg fun z => mul_nonneg
        (Real.rpow_nonneg (by linarith [IsMetricOn.jetEnergy_nonneg hG z (g z) (Q z)]) _)
        (div_nonneg (add_nonneg (apply_self_nonneg_of_isMetricOn hG _ _)
          (apply_self_nonneg_of_isMetricOn hG _ _)) (roundDensity_pos z).le)
    have := hκle.trans (mul_le_mul_of_nonneg_left hbound hK₀')
    nlinarith [mul_nonneg hε.le hdef']
  obtain ⟨hfc, hPm, hpi, hrel⟩ := hcm.chart_facts hG hK hε.le (by linarith)
  obtain ⟨hgc, hQm, hqi, -⟩ := hcm.symm.chart_facts hG hK hε.le (by linarith)
  obtain ⟨hEg, hentg, hSg, hκg⟩ := hcm.transfer hG hK hε.le (by linarith) hent hκ
  have hk1 := key f g P Q hcm hΛ hent hentθ hκ
  have hk2 := key g f Q P hcm.symm (hEg.trans_le hΛ) hentg (by rwa [hSg]) hκg
  have hiΦ := (integral_stressTerms_le hG hε.le (by linarith) hfc hPm hpi).2.1
  have hiΨ := (integral_stressTerms_le hG hε.le (by linarith) hgc hQm hqi).2.1
  refine ⟨hiΦ, ?_⟩
  have hcond : ∀ᵐ z, z ∉ ball (0 : ℂ) 1 → ‖jetHopf G (f z) (P z)‖ / roundDensity z =
      ‖jetHopf G (g z⁻¹) (Q z⁻¹)‖ / roundDensity z⁻¹ := by
    filter_upwards [hrel, ae_ne_zero] with z hz hz0 _
    have hw := inv_ne_zero hz0
    have hr := roundDensity_inv_sq hw
    rw [inv_inv] at hr
    rw [hcm.eq_inv z hz0, norm_jetHopf_inv (hG.symm _) hz, hr,
      mul_div_mul_left _ _ (normSq_pos.2 (by simpa using hw : -z⁻¹ ^ 2 ≠ 0)).ne']
  rw [(integral_eq_add_of_inv one_pos (f := fun z => ‖jetHopf G (f z) (P z)‖)
    (g := fun z => ‖jetHopf G (g z) (Q z)‖) hiΦ.norm.integrableOn hiΨ.norm.integrableOn hcond).2,
    inv_one]
  have hmono : ∀ {F : ℂ → ℂ}, Integrable F →
      ∫ z in ball (0 : ℂ) 1, ‖F z‖ ≤ ∫ z in closedBall (0 : ℂ) 1, ‖F z‖ := fun hF =>
    setIntegral_mono_set hF.norm.integrableOn (ae_of_all _ fun z => norm_nonneg _)
      ball_subset_closedBall.eventuallyLE
  linarith [hmono hiΦ, hmono hiΨ]

end Riemannian.Width
