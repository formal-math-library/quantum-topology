/-
The Hopf density of a critical limit of small entropy is small.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.CriticalMap
import Canon.Lemmas.Riemannian.Surgery.Width.HopfLimit
import Canon.Lemmas.Riemannian.Surgery.Width.HopfVanish

/-!
# The Hopf density of a critical limit of small entropy

A limit of maps with two derivatives that has no first variation for the perturbed energy of
exponent `1 + ε` satisfies the weak stress equation in its chart.  Where the Bochner inequality
bounds its weighted defects by a multiple of `1 / ε`, its truncated Hopf density has a modulus
polynomial in the truncation and in `1 / ε`.  So its Hopf density is small on the unit disc when
`ε` and `ε` times the derivative of the energy in the parameter are small.

## Main results

* `Riemannian.Width.integral_stressTerms_le`: the terms of the equation against the energy.
* `Riemannian.Width.exists_hopf_small_of_jetLimit`: the Hopf density is small.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open StableMappingClass.Moduli

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {ε : ℝ} {f : ℂ → E} {P : ℂ → ℂ →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The perturbed energy and its derivative in the parameter as integrals in the jet. -/
theorem limitEnergy_eq_jet :
    limitEnergy G ε f P = ∫ z, roundDensity z * perturb (1 + ε) (jetEnergy G z (f z) (P z)) ∧
      entropyDensity G ε f P =
        fun z => roundDensity z * perturbDeriv (1 + ε) (jetEnergy G z (f z) (P z)) :=
  ⟨rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The energy and the terms of the stress equation are bounded by the perturbed energy. -/
theorem integral_stressTerms_le (hG : IsMetricOn G univ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hf : Continuous f) (hP : AEStronglyMeasurable P volume)
    (hi : Integrable fun z => roundDensity z * perturb (1 + ε) (jetEnergy G z (f z) (P z))) :
    let e := fun z => jetEnergy G z (f z) (P z)
    let d := fun z => jetStressDefect G ε z (f z) (P z)
    Integrable (fun z => roundDensity z * e z) ∧
      Integrable (fun z => jetHopf G (f z) (P z)) ∧
      Integrable (fun z => jetWeightedHopf G ε z (f z) (P z)) ∧
      Integrable (fun z => ((roundDensity z * d z : ℝ) : ℂ)) ∧
      Integrable (fun z => (d z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z) ∧
      (∫ z, roundDensity z * e z) ≤ limitEnergy G ε f P ∧
      (∫ z, ‖jetWeightedHopf G ε z (f z) (P z)‖) ≤
        2 * limitEnergy G ε f P + ∫ z, roundDensity z ∧
      ∫ z, (‖-((roundDensity z * d z : ℝ) : ℂ)‖ +
          ‖(d z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z‖) ≤
        ε * (2 * limitEnergy G ε f P + ∫ z, roundDensity z) := by
  intro e d
  have hm : AEStronglyMeasurable (fun z => (z, f z, P z)) volume :=
    aestronglyMeasurable_id.prodMk (hf.aestronglyMeasurable.prodMk hP)
  obtain ⟨hec, hΦc, hFc, hdc⟩ := continuous_jetHopf_terms hG hε
    (z := fun j : ℂ × E × (ℂ →L[ℝ] E) => j.1) continuous_fst continuous_snd.fst continuous_snd.snd
  have hem := hec.comp_aestronglyMeasurable hm
  have hdm := hdc.comp_aestronglyMeasurable hm
  have hFm := hFc.comp_aestronglyMeasurable hm
  have hΦm := hΦc.comp_aestronglyMeasurable hm
  simp only [Function.comp_def] at hem hdm hFm hΦm
  have hρm : AEStronglyMeasurable roundDensity volume := continuous_roundDensity.aestronglyMeasurable
  have hρw : Continuous (wirtinger fun w => (roundDensity w : ℂ)) := by
    simpa [continuousOn_univ] using (continuousOn_wirtinger (f := fun w => (roundDensity w : ℂ))
      isOpen_univ (ofRealCLM.contDiff.comp contDiff_roundDensity).contDiffOn).1
  have he0 : ∀ z, 0 ≤ e z := fun z => IsMetricOn.jetEnergy_nonneg hG _ _ _
  set p := fun z => roundDensity z * perturb (1 + ε) (e z) with hpdef
  set b := fun z => p z + ε * (p z + roundDensity z / 2) with hb
  have hbi : Integrable b :=
    hi.add ((hi.add (integrable_roundDensity.div_const 2)).const_mul ε)
  -- pointwise bounds
  have hep : ∀ z, roundDensity z * e z ≤ p z := fun z =>
    mul_le_mul_of_nonneg_left (le_perturb (by linarith) (he0 z)) (roundDensity_pos z).le
  have hd0 : ∀ z, 0 ≤ d z := fun z => (jetStress_le hG hε _ _ _).2.1
  have hdb : ∀ z, roundDensity z * d z ≤ ε * (p z + roundDensity z / 2) := fun z => by
    have h := rpow_mul_sub_perturb_le (a := 1 + ε) (by linarith) (he0 z)
    rw [add_sub_cancel_left] at h
    simp only [d, jetStressDefect]
    refine (mul_le_mul_of_nonneg_left h (roundDensity_pos z).le).trans_eq ?_
    simp only [hpdef, e]
    ring
  have hwb : ∀ z, (1 + 2 * e z) ^ ε * (roundDensity z * e z) ≤ b z := fun z => by
    have hsplit : (1 + 2 * e z) ^ ε * (roundDensity z * e z) =
        roundDensity z * d z + p z := by
      simp only [d, jetStressDefect, hpdef, e]
      ring
    rw [hsplit]
    simp only [hb]
    linarith [hdb z]
  have hFb : ∀ z, ‖jetWeightedHopf G ε z (f z) (P z)‖ ≤ b z := fun z =>
    (jetStress_le hG hε _ _ _).1.trans (hwb z)
  have hkb : ∀ z, ‖(d z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z‖ ≤
      roundDensity z * d z := fun z => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_wirtinger_roundDensity_le z) (hd0 z)
  have hie : Integrable fun z => roundDensity z * e z := hi.mono' (hρm.mul hem)
    (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (roundDensity_pos z).le (he0 z))]
      exact hep z)
  have hid : Integrable fun z => roundDensity z * d z :=
    ((hi.add (integrable_roundDensity.div_const 2)).const_mul ε).mono' (hρm.mul hdm)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (roundDensity_pos z).le (hd0 z))]
        exact hdb z)
  have hiF : Integrable fun z => jetWeightedHopf G ε z (f z) (P z) :=
    hbi.mono' hFm (ae_of_all _ hFb)
  have hik : Integrable fun z => (d z : ℂ) * wirtinger (fun w => (roundDensity w : ℂ)) z :=
    hid.mono' ((continuous_ofReal.comp_aestronglyMeasurable hdm).mul hρw.aestronglyMeasurable)
      (ae_of_all _ hkb)
  refine ⟨hie, hie.mono' hΦm (ae_of_all _ fun z =>
      norm_jetHopf_le hG.symm (apply_self_nonneg_of_isMetricOn hG _)), hiF, hid.ofReal, hik,
    (integral_mono hie hi hep).trans_eq limitEnergy_eq_jet.1.symm, ?_, ?_⟩
  · refine (integral_mono hiF.norm hbi hFb).trans ?_
    have hph : Integrable fun z => p z + roundDensity z / 2 :=
      hi.add (integrable_roundDensity.div_const 2)
    simp only [hb]
    rw [integral_add hi (hph.const_mul ε), integral_const_mul,
      integral_add hi (integrable_roundDensity.div_const 2), integral_div,
      (limitEnergy_eq_jet (G := G) (ε := ε) (f := f) (P := P)).1]
    have h0 : 0 ≤ ∫ z, p z := integral_nonneg fun z => le_trans
      (mul_nonneg (roundDensity_pos z).le (he0 z)) (hep z)
    have h1 : 0 ≤ ∫ z, roundDensity z := integral_nonneg fun z => (roundDensity_pos z).le
    nlinarith [mul_le_of_le_one_left h0 hε1, mul_le_of_le_one_left h1 hε1]
  · have hρd : ∀ z, ‖-((roundDensity z * d z : ℝ) : ℂ)‖ = roundDensity z * d z := fun z => by
      rw [norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (roundDensity_pos z).le (hd0 z))]
    simp only [hρd]
    refine (integral_mono (hid.add hik.norm)
      (((hi.add (integrable_roundDensity.div_const 2)).const_mul ε).const_mul 2)
      fun z => ?_).trans_eq ?_
    · simp only [Pi.add_apply]
      linarith [hkb z, hdb z]
    · rw [integral_const_mul, integral_const_mul,
        show (p + fun x => roundDensity x / 2) = fun x => p x + roundDensity x / 2 from rfl,
        integral_add hi (integrable_roundDensity.div_const 2), integral_div,
        (limitEnergy_eq_jet (G := G) (ε := ε) (f := f) (P := P)).1]
      ring

/-- **The Hopf density of a critical limit of small entropy is small.**  The bound on the weighted
defects is that of the integrated Bochner inequality. -/
theorem exists_hopf_small_of_jetLimit {η : ℝ} (hη : 0 < η) (Λ K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (f : ℂ → E)
      (P : ℂ → ℂ →L[ℝ] E), IsMetricOn G univ → 0 < ε → ε ≤ θ → Continuous f →
      AEStronglyMeasurable P volume →
      Integrable (fun z => roundDensity z * perturb (1 + ε) (jetEnergy G z (f z) (P z))) →
      limitEnergy G ε f P ≤ Λ → Integrable (entropyDensity G ε f P) →
      ε * limitEntropy G ε f P ≤ θ →
      (∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ →
        ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z) (derivPair (P z)) (ξ z)
          (derivPair (fderiv ℝ ξ z)) = 0) →
      (∀ R : ℝ, ∃ v H, IsJetLimit R v f P H) →
      ∀ (v : ℕ → ℂ → E) (H : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] E) (δ : ℝ), IsJetLimit 2 v f P H →
        0 < δ → δ ≤ 1 →
        (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 2),
          tensionSq G (f z) (P z) (H z) ≤ 4 * ε ^ 2 * defectSq G z (f z) (P z) (H z)) →
        (∫ z in ball (0 : ℂ) 2, (jetEnergy G z (f z) (P z) + δ) ^ (ε - 1) *
          (defectSq G z (f z) (P z) (H z) / roundDensity z)) ≤ K / ε →
        ∫ z in closedBall (0 : ℂ) 1, ‖jetHopf G (f z) (P z)‖ ≤ η := by
  set Λ' := max Λ 0
  set K' := max K 0
  set I₀ := ∫ z, roundDensity z
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun z => (roundDensity_pos z).le
  set E' := 2 * Λ' + I₀ with hE'
  have hΛ' : 0 ≤ Λ' := le_max_right _ _
  have hK' : 0 ≤ K' := le_max_right _ _
  obtain ⟨θ₀, hθ₀, hvan⟩ := exists_hopf_vanish hη E' (A := 4 * K' + 28 * E' + 1)
    (by linarith [show 0 ≤ E' by positivity]) 1
  refine ⟨min (1 / 2) (θ₀ / (4 + 2 * Λ')), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun G ε f P hG hε hεθ hf hP hi hΛ hent hentθ hcrit hjet v H δ hv hδ hδ1 hτ hslack => ?_⟩
  have hε2 : ε ≤ 1 / 2 := hεθ.trans (min_le_left _ _)
  have hεθ₀ : ε * (4 + 2 * Λ') ≤ θ₀ :=
    (le_div_iff₀ (by positivity)).1 (hεθ.trans (min_le_right _ _))
  obtain ⟨hie, hiΦ, hiF, hih, hik, hE, hF, hhk⟩ :=
    integral_stressTerms_le hG hε.le (by linarith) hf hP hi
  have hEE' : 2 * limitEnergy G ε f P + I₀ ≤ E' := by
    linarith [hΛ.trans (le_max_left Λ 0)]
  set e := fun z => jetEnergy G z (f z) (P z)
  have he0 : ∀ z, 0 ≤ e z := fun z => IsMetricOn.jetEnergy_nonneg hG _ _ _
  -- the entropy
  have hlog : (fun z => roundDensity z * ((1 + 2 * e z) ^ (1 + ε) * Real.log (1 + 2 * e z))) =
      fun z => 2 * (1 + ε) * entropyDensity G ε f P z +
        2 * (roundDensity z * perturb (1 + ε) (e z)) := funext fun z => by
    rw [rpow_mul_log_eq (by linarith) (e z), (limitEnergy_eq_jet (f := f) (P := P)).2]
    ring
  have hlogi : Integrable fun z =>
      roundDensity z * ((1 + 2 * e z) ^ (1 + ε) * Real.log (1 + 2 * e z)) := by
    rw [hlog]
    exact (hent.const_mul _).add (hi.const_mul 2)
  have hlogθ : (1 + ε - 1) *
      ∫ z, roundDensity z * ((1 + 2 * e z) ^ (1 + ε) * Real.log (1 + 2 * e z)) ≤ θ₀ := by
    rw [hlog, integral_add (hent.const_mul _) (hi.const_mul 2), integral_const_mul,
      integral_const_mul, ← (limitEnergy_eq_jet (f := f) (P := P)).1, ← limitEntropy,
      add_sub_cancel_left]
    have h0 : 0 ≤ limitEntropy G ε f P := integral_nonneg fun z => by
      rw [(limitEnergy_eq_jet (f := f) (P := P)).2]
      exact mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (he0 z))
    have hθle : min (1 / 2 : ℝ) (θ₀ / (4 + 2 * Λ')) * (4 + 2 * Λ') ≤ θ₀ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left (hΛ.trans (le_max_left Λ 0)) hε.le,
      mul_le_mul_of_nonneg_left hεθ hΛ', mul_nonneg hε.le h0]
  refine hvan (1 + ε) e (fun z => jetHopf G (f z) (P z))
    (fun z => jetWeightedHopf G ε z (f z) (P z))
    (fun z => -((roundDensity z * jetStressDefect G ε z (f z) (P z) : ℝ) : ℂ))
    (fun z => (jetStressDefect G ε z (f z) (P z) : ℂ) *
      wirtinger (fun w => (roundDensity w : ℂ)) z) (by linarith)
    (by nlinarith) he0 hie (hE.trans (by linarith [hΛ.trans (le_max_left Λ 0)])) hlogi hlogθ hiΦ
    (fun z => norm_jetHopf_le hG.symm (apply_self_nonneg_of_isMetricOn hG _)) (fun z => ?_)
    hiF hih.neg hik (hF.trans hEE')
    (by rw [add_sub_cancel_left]; exact hhk.trans (mul_le_mul_of_nonneg_left hEE' hε.le))
    (fun ψ hψ hψc => ?_) fun L hL y hy => ?_
  · rw [add_sub_cancel_left, jetWeightedHopf, ← sub_one_mul, norm_mul, ← ofReal_one, ← ofReal_sub,
      norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2
        (Real.one_le_rpow (by linarith [he0 z]) hε.le))]
    refine (mul_le_mul_of_nonneg_left (norm_jetHopf_le (z := z) hG.symm
      (apply_self_nonneg_of_isMetricOn hG _))
      (sub_nonneg.2 (Real.one_le_rpow (by linarith [he0 z]) hε.le))).trans_eq ?_
    ring
  · obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_ball (0 : ℂ)
    obtain ⟨w, H', hw⟩ := hjet R
    have h := hw.stress_equation hG hε.le hε2 hf.aestronglyMeasurable.restrict hcrit hψ hψc hR
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    obtain ⟨hwc, hwc'⟩ := continuousOn_wirtinger isOpen_univ hψ1.contDiffOn
    simp only [continuousOn_univ] at hwc hwc'
    have hbd : ∀ {q : ℂ → ℂ}, Continuous q → HasCompactSupport q → ∀ {F : ℂ → ℂ}, Integrable F →
        Integrable fun z => F z * q z := fun {q} hq hqc {F} hF => by
      obtain ⟨C, hC⟩ := hqc.exists_bound_of_continuous hq
      exact hF.mul_bdd hq.aestronglyMeasurable (ae_of_all _ hC)
    have hsup : ∀ z, z ∉ tsupport ψ → wirtinger ψ z = 0 ∧ wirtingerBar ψ z = 0 := fun z hz => by
      simp [wirtinger, wirtingerBar, fderiv_of_notMem_tsupport ℝ hz]
    have i1 := hbd hwc' (HasCompactSupport.intro hψc.isCompact fun z hz => (hsup z hz).2) hiF
    have i2 := hbd hwc (HasCompactSupport.intro hψc.isCompact fun z hz => (hsup z hz).1) hih
    have i3 := hbd hψ.continuous hψc hik
    simp only [jetStress] at h
    rw [integral_add (f := fun z => jetWeightedHopf G ε z (f z) (P z) * wirtingerBar ψ z +
        ((roundDensity z * jetStressDefect G ε z (f z) (P z) : ℝ) : ℂ) * wirtinger ψ z)
      (i1.add i2) i3, integral_add i1 i2] at h
    simp only [neg_mul, integral_neg]
    linear_combination h
  · obtain ⟨-, ⟨hqi, -⟩, hDi, -⟩ := hv.tendsto_bochner hG (by linarith : ε ≤ 1) hδ
    have hq : ∫ z in ball (0 : ℂ) 2, (e z + δ) ^ (ε - 1) *
        ((tensionSq G (f z) (P z) (H z) + defectSq G z (f z) (P z) (H z)) / roundDensity z) ≤
          2 * (K' / ε) := by
      refine (integral_mono_ae hqi (hDi.const_mul 2) ?_).trans ?_
      · filter_upwards [hτ] with z hz
        have hD : 0 ≤ defectSq G z (f z) (P z) (H z) :=
          add_nonneg (apply_self_nonneg_of_isMetricOn hG _ _)
            (apply_self_nonneg_of_isMetricOn hG _ _)
        have hε4 : 4 * ε ^ 2 ≤ 1 := by nlinarith
        have hz' := hz.trans (mul_le_of_le_one_left hD hε4)
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [he0 z]) _)
        rw [← mul_div_assoc]
        gcongr
        · exact (roundDensity_pos z).le
        · linarith
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hslack.trans (by gcongr; exact le_max_left _ _)) zero_le_two
    have he2 : ∫ z in ball (0 : ℂ) 2, roundDensity z * e z ≤ E' :=
      (setIntegral_le_integral hie (ae_of_all _ fun z =>
        mul_nonneg (roundDensity_pos z).le (he0 z))).trans
        (hE.trans (by linarith [hΛ.trans (le_max_left Λ 0)]))
    have hmod := hv.integral_truncHopf_sub_translate_le hG hε.le (by linarith) hδ hδ1 hL
      hf.aestronglyMeasurable.restrict hy
    simp only [jetTruncHopf, Complex.real_smul] at hmod
    refine hmod.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg y))
    rw [add_sub_cancel_left, pow_one]
    have hL0 : 0 < L := by linarith
    have hKL : K' / ε ≤ K' * (L / ε) := by
      rw [mul_div_assoc']; gcongr; exact le_mul_of_one_le_right hK' hL
    have hEL : L * E' ≤ E' * (L / ε) := by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hε).2 (by nlinarith)) (by positivity)
    have h28 : 28 * L * ∫ z in ball (0 : ℂ) 2, roundDensity z * e z ≤ 28 * (E' * (L / ε)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he2 hL0.le).trans hEL)
        (by norm_num)
    nlinarith [show 0 ≤ L / ε by positivity]

end Riemannian.Width
