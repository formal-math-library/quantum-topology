/-
The sheets of a curve near an end as slow families.
-/
import Canon.Lemmas.Calculus.SmoothTransition
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowFamily
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Sheets as slow families

The sheets of a holomorphic curve near an end are defined over a half-plane. We cut them off at a
large height and obtain functions on the whole plane. In lengths `ρ⁻¹` they move slowly, uniformly
in `ρ ≥ 1`, and their speed decays exponentially with the height.

## Main results

* `SeibergWitten.VortexEnd.scaledSheet`: the sheets, cut off and in lengths `ρ⁻¹`.
* `SeibergWitten.VortexEnd.IsSheets.exists_isSlow`: they are slow.
-/

open Complex Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A function on a half-plane, cut off at the height `s`. -/
def cutSheet (s : ℝ) (f : ℂ → ℂ) (b : ℂ) : ℂ := Real.smoothTransition (b.re - s) • f b

theorem cutSheet_of_le {s : ℝ} (f : ℂ → ℂ) {b : ℂ} (h : b.re ≤ s) : cutSheet s f b = 0 := by
  rw [cutSheet, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem cutSheet_of_add_one_le {s : ℝ} (f : ℂ → ℂ) {b : ℂ} (h : s + 1 ≤ b.re) :
    cutSheet s f b = f b := by
  rw [cutSheet, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- The real derivatives of a holomorphic function. -/
private theorem norm_iteratedFDeriv_le_of_norm_le {f : ℂ → ℂ} {S : ℝ}
    (hf : DifferentiableOn ℂ f {b | S < b.re}) {b : ℂ} (hb : S + 1 < b.re) {M : ℝ}
    (hM : ∀ c : ℂ, b.re - 1 ≤ c.re → ‖f c‖ ≤ M) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f b‖ ≤ n.factorial * M := by
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have h1 (c : ℂ) (hc : c ∈ closedBall b 1) : b.re - 1 ≤ c.re := by
    have h2 := (abs_re_le_norm (b - c)).trans (mem_closedBall_iff_norm'.1 hc)
    rw [sub_re] at h2
    linarith [(abs_le.1 h2).2]
  have h2 : ContDiffAt ℂ n f b := (hf.contDiffOn hU).contDiffAt (hU.mem_nhds
    (show S < b.re by linarith))
  rw [← h2.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (DifferentiableOn.diffContOnCl (hf.mono fun c hc => ?_)) fun c hc =>
      hM c (h1 c (sphere_subset_closedBall hc))).trans_eq (by rw [one_pow, div_one])
  rw [closure_ball b one_ne_zero] at hc
  exact (by linarith : S < b.re - 1).trans_le (h1 c hc)

/-- The derivatives of the cut-off function. -/
private theorem exists_norm_iteratedFDeriv_smoothTransition_re_le (j : ℕ) : ∃ c : ℝ,
    ∀ (s : ℝ) (b : ℂ),
      ‖iteratedFDeriv ℝ j (fun b : ℂ => Real.smoothTransition (b.re - s)) b‖ ≤ c := by
  obtain ⟨c, hc⟩ := Real.smoothTransition.exists_norm_iteratedFDeriv_le j
  refine ⟨c, fun s b => ?_⟩
  have h1 : ContDiff ℝ ∞ fun t => Real.smoothTransition (t - s) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  refine (congrArg norm (reCLM.iteratedFDeriv_comp_right h1 b (mod_cast le_top))).trans_le ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, reCLM_norm, one_pow, mul_one, iteratedFDeriv_comp_sub]
  exact hc _

/-- **The derivatives** of a function on a half-plane that is cut off. -/
theorem exists_norm_iteratedFDeriv_cutSheet_le (μ : ℝ) (n : ℕ) : ∃ C : ℝ, ∀ {f : ℂ → ℂ} {S K s : ℝ},
    0 ≤ μ → 0 ≤ K → DifferentiableOn ℂ f {b | S < b.re} →
      (∀ b : ℂ, S < b.re → ‖f b‖ ≤ K * Real.exp (-(μ * b.re))) → S + 1 < s →
        ContDiff ℝ ∞ (cutSheet s f) ∧
          ∀ b, ‖iteratedFDeriv ℝ n (cutSheet s f) b‖ ≤ C * K * Real.exp (-(μ * max b.re s)) := by
  choose c hc using exists_norm_iteratedFDeriv_smoothTransition_re_le
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c i * ((n - i).factorial * Real.exp μ),
    fun {f S K s} hμ hK hf hfK hs => ?_⟩
  have hU : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have ht : ContDiff ℝ ∞ fun b : ℂ => Real.smoothTransition (b.re - s) :=
    Real.smoothTransition.contDiff.comp (reCLM.contDiff.sub contDiff_const)
  have hf' : ContDiffOn ℝ ∞ f {b | S < b.re} := (hf.contDiffOn hU).restrict_scalars ℝ
  have h0 {b : ℂ} (hb : b.re < s) : cutSheet s f =ᶠ[𝓝 b] fun _ => 0 :=
    mem_of_superset ((isOpen_lt continuous_re continuous_const).mem_nhds hb)
      fun c hc => cutSheet_of_le f (le_of_lt hc)
  refine ⟨contDiff_iff_contDiffAt.2 fun b => ?_, fun b => ?_⟩
  · obtain hb | hb := lt_or_ge b.re s
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 hb)
    · exact ht.contDiffAt.smul (hf'.contDiffAt (hU.mem_nhds (show S < b.re by linarith)))
  obtain hb | hb := lt_or_ge b.re s
  · rw [((h0 hb).iteratedFDeriv ℝ n).self_of_nhds]
    have h1 (i : ℕ) : 0 ≤ c i := (norm_nonneg _).trans (hc i 0 0)
    have h2 : iteratedFDeriv ℝ n (fun _ : ℂ => (0 : ℂ)) b = 0 := by simp
    rw [h2, norm_zero]
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * c i *
      ((n - i).factorial * Real.exp μ) := Finset.sum_nonneg fun i _ => by
        have := h1 i
        positivity
    positivity
  · have hbS : b ∈ {b : ℂ | S < b.re} := show S < b.re by linarith
    rw [max_eq_left hb, ← iteratedFDerivWithin_of_isOpen n hU hbS]
    refine (norm_iteratedFDerivWithin_smul_le ht.contDiffOn hf' hU.uniqueDiffOn hbS
      (mod_cast le_top)).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen _ hU hbS, iteratedFDerivWithin_of_isOpen _ hU hbS]
    have h1 := norm_iteratedFDeriv_le_of_norm_le hf (b := b) (by linarith)
      (M := K * Real.exp (-(μ * (b.re - 1)))) (fun c hc => (hfK c (by linarith)).trans (by gcongr))
      (n - i)
    have h2 : Real.exp (-(μ * (b.re - 1))) = Real.exp μ * Real.exp (-(μ * b.re)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2] at h1
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hc i s b) (Nat.cast_nonneg _)) h1
      (norm_nonneg _) ?_).trans_eq (by ring)
    exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hc i 0 0))

variable {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The sheets have a common exponent. -/
theorem IsSheets.exists_norm_le (ha : IsSheets τ φ S a) (hτ : 0 < τ) : ∃ μ K S' : ℝ, 0 < μ ∧ 0 ≤ K ∧
    S ≤ S' ∧ ∀ i b, S' < b.re → ‖a i b‖ ≤ K * Real.exp (-(μ * b.re)) := by
  have h (i : Fin m) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ᶠ K in atTop, ∀ᶠ S' in atTop, ∀ b : ℂ, S' < b.re →
      ‖a i b‖ ≤ K * Real.exp (-(μ * b.re)) := by
    obtain h | ⟨μ, K, S', -, -, hμ, -, -, -, h⟩ := ha.exists_exponent hτ i
    · refine Eventually.of_forall fun μ => (eventually_ge_atTop 0).mono fun K hK =>
        (eventually_ge_atTop S).mono fun S' hS b hb => ?_
      rw [h b (by linarith), norm_zero]
      positivity
    · filter_upwards [Ioo_mem_nhdsGT hμ] with μ' hμ'
      filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 0] with K' hK hK0
      filter_upwards [eventually_ge_atTop S', eventually_ge_atTop 0] with S hS hS0 b hb
      refine (h b (by linarith)).2.trans (mul_le_mul hK (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.exp_pos _).le hK0)
      exact mul_le_mul_of_nonneg_right hμ'.2.le (by linarith)
  have h1 := eventually_all.2 h
  simp only [← eventually_all] at h1
  obtain ⟨μ, h1, hμ⟩ := (h1.and eventually_mem_nhdsWithin).exists
  obtain ⟨K, h1, hK⟩ := (h1.and (eventually_ge_atTop 0)).exists
  obtain ⟨S', h1, hS⟩ := (h1.and (eventually_ge_atTop S)).exists
  exact ⟨μ, K, S', hμ, hK, hS, h1⟩

/-- The sheets in lengths `ρ⁻¹`, cut off at the height `s`. -/
def scaledSheet (ρ s : ℝ) (f : ℂ → ℂ) (b : ℂ) : ℂ := ρ • cutSheet s f (ρ⁻¹ • b)

theorem IsSheets.exists_scaledSheet_add (ha : IsSheets τ φ S a) : ∃ σ : Equiv.Perm (Fin m),
    ∀ {ρ s : ℝ}, 0 < ρ → S ≤ s → ∀ i b, scaledSheet ρ s (a i) (b + ρ * τ * I) =
      exp (-(φ * I)) * scaledSheet ρ s (a (σ i)) b := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  refine ⟨σ, fun {ρ s} hρ hs i b => ?_⟩
  have h1 : ρ⁻¹ • (b + ρ * τ * I) = ρ⁻¹ • b + τ * I := by
    rw [smul_add, real_smul, real_smul, ofReal_inv, mul_assoc, inv_mul_cancel_left₀
      (ofReal_ne_zero.2 hρ.ne')]
  have h2 : (ρ⁻¹ • b + τ * I).re = (ρ⁻¹ • b).re := by simp
  rw [scaledSheet, scaledSheet, h1, mul_smul_comm]
  congr 1
  obtain h | h := le_or_gt (ρ⁻¹ • b).re s
  · rw [cutSheet_of_le _ h, cutSheet_of_le _ (h2.trans_le h), mul_zero]
  · rw [cutSheet, cutSheet, h2, hσ i _ (hs.trans_lt h), mul_smul_comm]

/-- **The sheets are slow** at large heights, and they become slower. -/
theorem IsSheets.exists_isSlow (ha : IsSheets τ φ S a) (hτ : 0 < τ) (n : ℕ) {δ₀ ν : ℝ}
    (hδ₀ : 0 < δ₀) (hν : 0 < ν) : ∃ μ s : ℝ, 0 < μ ∧ S < s ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∃ δ : ℂ → ℝ,
      IsSlow δ n (fun i => scaledSheet ρ s (a i)) ∧ (∀ b, 0 < δ b ∧ δ b ≤ δ₀) ∧
        (∀ b c, δ b ≤ Real.exp (ν * ‖b - c‖) * δ c) ∧
          ∀ b : ℂ, s < b.re → δ (ρ * b) ≤ Real.exp (-(μ * (b.re - s))) := by
  obtain ⟨μ, K, S', hμ, hK, hS, haK⟩ := ha.exists_norm_le hτ
  choose C hC using exists_norm_iteratedFDeriv_cutSheet_le μ
  -- the height `s`
  obtain ⟨s, hs, hsC⟩ : ∃ s, S' + 1 < s ∧
      ∀ j ≤ n, C j * K * Real.exp (-(μ * s)) ≤ min δ₀ 1 ^ n := by
    have h1 (j : ℕ) : Tendsto (fun s => C j * K * Real.exp (-(μ * s))) atTop (𝓝 (C j * K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)).const_mul _
    have h2 : ∀ᶠ s in atTop, ∀ j ∈ Finset.range (n + 1),
        C j * K * Real.exp (-(μ * s)) ≤ min δ₀ 1 ^ n :=
      (eventually_all_finset _).2 fun j _ => (h1 j).eventually_le_const (by
        rw [mul_zero]
        exact pow_pos (lt_min hδ₀ one_pos) n)
    obtain ⟨s, hs, h3⟩ := ((eventually_gt_atTop (S' + 1)).and h2).exists
    exact ⟨s, hs, fun j hj => h3 j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (μ / (n + 1)) ν := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact lt_min (by positivity) hν
  have hη1 : η ≤ μ / (n + 1) ∧ η ≤ ν := le_min_iff.1 hη.le
  have hd0 : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
  refine ⟨η, s, hη0, by linarith, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hcut (i : Fin m) (j : ℕ) := hC j hμ.le hK ((ha.differentiableOn i).mono fun b hb =>
    hS.trans_lt hb) (haK i) hs
  have hle (b : ℂ) : Real.exp (-(η * (max (b.re / ρ) s - s))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hη0.le (sub_nonneg.2 (le_max_right _ _))))
  refine ⟨fun b => min δ₀ 1 * Real.exp (-(η * (max (b.re / ρ) s - s))), ⟨fun i => ?_,
    fun i j b hj hjn => ?_⟩, fun b => ⟨by positivity, ?_⟩, fun b c => ?_, fun b hb => ?_⟩
  · exact ((hcut i 0).1.comp (contDiff_const_smul _)).const_smul _
  · have h1 : ContDiff ℝ ∞ fun b : ℂ => cutSheet s (a i) (ρ⁻¹ • b) :=
      (hcut i 0).1.comp (contDiff_const_smul _)
    have h2 : iteratedFDeriv ℝ j (scaledSheet ρ s (a i)) b =
        ρ • ρ⁻¹ ^ j • iteratedFDeriv ℝ j (cutSheet s (a i)) (ρ⁻¹ • b) := by
      refine (iteratedFDeriv_const_smul_apply' (contDiff_infty.1 h1 j).contDiffAt).trans ?_
      rw [iteratedFDeriv_comp_const_smul _ (contDiff_infty.1 (hcut i 0).1 j)]
    have h3 : ρ * ρ⁻¹ ^ j ≤ 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [pow_succ', mul_inv_cancel_left₀ hρ0.ne']
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ)
    have h4 : (ρ⁻¹ • b).re = b.re / ρ := by
      rw [real_smul, re_ofReal_mul, div_eq_inv_mul]
    have h5 := (hcut i j).2 (ρ⁻¹ • b)
    rw [h4] at h5
    have h6 : 0 ≤ max (b.re / ρ) s - s := sub_nonneg.2 (le_max_right _ _)
    have h7 : j * η ≤ μ := by
      refine (mul_le_mul (Nat.cast_le.2 (hjn.trans n.le_succ)) hη1.1 hη0.le
        (Nat.cast_nonneg _)).trans_eq ?_
      push_cast
      field_simp
    rw [h2, ← mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg _) h3).trans (h5.trans ?_)
    have h8 : Real.exp (-(μ * max (b.re / ρ) s)) =
        Real.exp (-(μ * s)) * Real.exp (-(μ * (max (b.re / ρ) s - s))) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h8, ← mul_assoc, mul_pow, ← Real.exp_nat_mul, mul_neg, ← mul_assoc]
    exact mul_le_mul ((hsC j hjn).trans (pow_le_pow_of_le_one hd0.le (min_le_right _ _) hjn))
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h7 h6))) (Real.exp_pos _).le
      (by positivity)
  · exact (mul_le_of_le_one_right hd0.le (hle b)).trans (min_le_left _ _)
  · rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hd0.le
    have h1 : max (c.re / ρ) s - max (b.re / ρ) s ≤ ‖b - c‖ := by
      refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
      rw [← sub_div, abs_div, abs_of_pos hρ0, ← sub_re, norm_sub_rev]
      exact (div_le_self (abs_nonneg _) hρ).trans (abs_re_le_norm _)
    have h2 := mul_le_mul_of_nonneg_left h1 hη0.le
    have h3 := mul_le_mul_of_nonneg_right hη1.2 (norm_nonneg (b - c))
    linarith
  · have h1 : (ρ * b : ℂ).re / ρ = b.re := by
      rw [re_ofReal_mul, mul_div_cancel_left₀ _ hρ0.ne']
    beta_reduce
    rw [h1, max_eq_left hb.le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)

end SeibergWitten.VortexEnd
