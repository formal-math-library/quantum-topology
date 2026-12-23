import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.QuantumGamma
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Asymptotics of the interpolated quantum factorial

For the level `r` tending to infinity, `1 / Γ_r (r v + δ)` is at most `exp (r (ε - sinRate v))`
uniformly on compact subsets of the strip.
-/

noncomputable section

open Filter Topology Complex SixJ Metric

namespace QuantumGroup.SixJAsymptotic

/-- The logarithm of `Γ_r` off the cut. -/
def gammaLog (r : ℕ) (z : ℂ) : ℂ :=
  r * sinPotential (z / r) - sinLog (z / r) / 2 + (Real.log (2 * Real.pi ^ 2 / r) / 2 : ℝ) +
    (stirlingRem z + remainderSum r z)

/-- Off the cut `1 / Γ_r = exp (- gammaLog)`. -/
theorem invGamma_eq_exp {r : ℕ} {z : ℂ} (hz : z ∈ levelStrip r) (h : z ∈ slitPlane) :
    invGamma r z = exp (-gammaLog r z) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast pos_of_mem_levelStrip hz
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz0 : z ≠ 0 := slitPlane_ne_zero h
  rw [invGamma, ← exp_stirlingLogGamma h, ← exp_neg, ← exp_add]
  congr 1
  have hlog : log (z / r) = log z - (Real.log r : ℂ) := by
    rw [show z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z by push_cast; ring,
      log_ofReal_mul (inv_pos.2 hr) hz0, Real.log_inv]
    push_cast; ring
  rw [gammaLog, gammaCorr, sinPotential, sinLog, stirlingLogGamma, hlog,
    Real.log_div (by positivity) hr.ne', Real.log_div (by positivity) hr.ne',
    Real.log_mul two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero), Real.log_pow,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hzr : (r : ℂ) * (z / r) = z := mul_div_cancel₀ _ hr0
  push_cast [natCast_log]
  linear_combination ((Real.log Real.pi : ℂ) + log z - log (r : ℂ) - 1) * hzr

/-- The variation of the remainders is small at a distance proportional to `r` from `± r`. -/
theorem exists_norm_remainderSum_le :
    ∃ C, 0 ≤ C ∧ ∀ (r : ℕ) (z : ℂ) (c : ℝ), 1 ≤ c → |z.re| + c ≤ r →
      ‖remainderSum r z‖ ≤ C * ‖z‖ / c ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_remainderTerm_le
  refine ⟨C * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 2, mul_nonneg hC.le (tsum_nonneg fun m => by positivity),
    fun r z c hc hz => ?_⟩
  have hb : ∀ m, ‖remainderTerm r z m‖ ≤ C * ‖z‖ / c ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := fun m => by
    refine (h r z m c hc hz).trans_eq ?_
    field_simp
  refine (tsum_of_norm_bounded (summable_one_div_succ_sq.mul_left (C * ‖z‖ / c ^ 2)).hasSum
    hb).trans_eq ?_
  rw [tsum_mul_left]
  ring

/-- The sine grows at most like the exponential of the imaginary part. -/
theorem norm_sin_le_exp (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖exp (-w * I) - exp (w * I)‖ ≤ Real.exp w.im + Real.exp (-w.im) := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_exp]
  have h2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.2 (le_abs_self _)
  have h3 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.2 (neg_le_abs _)
  rw [div_le_iff₀ two_pos]
  linarith

/-- The real part of `gammaLog` at `r u` is `r sinRate u` up to `O (log r)`. -/
theorem abs_re_gammaLog_sub_le {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (hJ : ∀ z : ℂ, 1 / 2 ≤ z.re → ‖stirlingRem z‖ ≤ C₁ / z.re) (hC₂ : 0 ≤ C₂)
    (hrem : ∀ (r : ℕ) (z : ℂ) (c : ℝ), 1 ≤ c → |z.re| + c ≤ r →
      ‖remainderSum r z‖ ≤ C₂ * ‖z‖ / c ^ 2)
    {r : ℕ} {u : ℂ} {c₀ R H : ℝ} (hc₀ : 0 < c₀) (hu : |u.re| + c₀ ≤ 1) (hR : ‖u‖ ≤ R)
    (hH : ‖sincLog u‖ ≤ H) (hr : 2 ≤ c₀ * r) (hre : 1 / 2 ≤ (r : ℝ) * u.re) :
    |(gammaLog r ((r : ℂ) * u)).re - r * sinRate u| ≤
      |Real.log Real.pi| + (R + 1) + H + |Real.log (2 * Real.pi ^ 2)| + 2 * C₁ +
        C₂ * (R + 1) * (4 / c₀ ^ 2) + Real.log 2 + 1 + Real.log r := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; linarith
  have hrp : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  set z := (r : ℂ) * u with hz
  have hzre : z.re = r * u.re := by simp [hz]
  have hzu : z / r = u := by rw [hz]; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hr0)
  have hlow : 1 / (2 * (r : ℝ)) ≤ ‖u‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [re_le_norm u]
  have hup : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hlow
  have l1 := Real.log_le_sub_one_of_pos hup
  have l2 : Real.log (1 / (2 * (r : ℝ))) ≤ Real.log ‖u‖ := Real.log_le_log (by positivity) hlow
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hrp.ne'] at l2
  obtain ⟨j1, j2⟩ := abs_le.1 (show |(stirlingRem z).re| ≤ 2 * C₁ from
    (abs_re_le_norm _).trans ((hJ z (hzre ▸ hre)).trans (by
      rw [div_le_iff₀ (by linarith)]; nlinarith)))
  obtain ⟨s1, s2⟩ := abs_le.1 (show |(remainderSum r z).re| ≤ C₂ * (R + 1) * (4 / c₀ ^ 2) by
    refine (abs_re_le_norm _).trans ((hrem r z (c₀ * r / 2) (by linarith) ?_).trans ?_)
    · rw [hzre, abs_mul, abs_of_pos hrp]; nlinarith
    · rw [hz, norm_mul, Complex.norm_natCast]
      have e : C₂ * ((r : ℝ) * ‖u‖) / (c₀ * r / 2) ^ 2 = C₂ * (‖u‖ / r) * (4 / c₀ ^ 2) := by
        field_simp; norm_num
      rw [e]
      gcongr
      exact (div_le_self (norm_nonneg _) hr1).trans (by linarith))
  obtain ⟨g1, g2⟩ := abs_le.1 ((abs_re_le_norm _).trans hH)
  have e : (gammaLog r z).re - r * sinRate u =
      -((Real.log Real.pi + Real.log ‖u‖ + (sincLog u).re) / 2) +
        Real.log (2 * Real.pi ^ 2 / r) / 2 + ((stirlingRem z).re + (remainderSum r z).re) := by
    simp [gammaLog, hzu, sinRate, sinLog, log_re]
    ring
  rw [e, Real.log_div (by positivity) hrp.ne', abs_le]
  have := Real.log_nonneg hr1
  have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  constructor <;>
    linarith [le_abs_self (Real.log Real.pi), neg_abs_le (Real.log Real.pi),
      le_abs_self (Real.log (2 * Real.pi ^ 2)), neg_abs_le (Real.log (2 * Real.pi ^ 2)),
      norm_nonneg u, (norm_nonneg _).trans hH]

/-- **The uniform bound.** -/
theorem eventually_norm_invGamma_le {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ unitStrip)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ v ∈ K, ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      (r : ℂ) * v + δ ∈ levelStrip r ∧
        ‖invGamma r ((r : ℂ) * v + δ)‖ ≤ Real.exp (r * (ε - sinRate v)) := by
  set S := K ∪ (fun v : ℂ => -v) '' K with hS
  have hSc : IsCompact S := hK.union (hK.image continuous_neg)
  have hSs : S ⊆ unitStrip := Set.union_subset hKs (by
    rintro _ ⟨v, hv, rfl⟩
    show |(-v).re| < 1
    rw [neg_re, abs_neg]; exact hKs hv)
  obtain ⟨η, hη, hηs⟩ := hSc.exists_cthickening_subset_open isOpen_unitStrip hSs
  set T := cthickening η S
  have hTc : IsCompact T := hSc.cthickening
  obtain ⟨c₀, hc₀, hc₀T⟩ : ∃ c₀ > 0, ∀ v ∈ T, |v.re| + c₀ ≤ 1 := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, by simp [hT]⟩
    · obtain ⟨v₁, hv₁, hmax⟩ := hTc.exists_isMaxOn hT continuous_re.abs.continuousOn
      exact ⟨1 - |v₁.re|, sub_pos.2 (hηs hv₁), fun v hv => by
        have : |v.re| ≤ |v₁.re| := hmax hv
        linarith⟩
  obtain ⟨R, hR⟩ := hTc.exists_bound_of_continuousOn (f := fun v : ℂ => v) continuous_id.continuousOn
  obtain ⟨H, hH⟩ := hTc.exists_bound_of_continuousOn
    (fun v hv => ((hasDerivAt_sincPrim (hηs hv)).2).continuousAt.continuousWithinAt :
      ContinuousOn sincLog T)
  obtain ⟨d, hd, hd'⟩ := uniformContinuousOn_iff.1
    (hTc.uniformContinuousOn_of_continuous (continuousOn_sinRate.mono hηs)) (ε / 4) (by linarith)
  obtain ⟨C₁, hC₁, hJ⟩ := exists_norm_stirlingRem_le
  obtain ⟨C₂, hC₂, hrem⟩ := exists_norm_remainderSum_le
  set A : ℝ := |Real.log Real.pi| + (|R| + 1) + |H| + |Real.log (2 * Real.pi ^ 2)| + 2 * C₁ +
    C₂ * (|R| + 1) * (4 / c₀ ^ 2) + Real.log 2 + 1 with hA
  have e1 : ∀ᶠ r : ℕ in atTop, A + 3 * Real.log r ≤ ε / 4 * r := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
      (c := ε / 24) (by positivity)
    filter_upwards [h, eventually_ge_atTop ⌈8 * A / ε⌉₊] with r hr hr'
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Nat.abs_cast] at hr
    have h8 : 8 * A / ε ≤ r := Nat.ceil_le.1 hr'
    rw [div_le_iff₀ hε] at h8
    nlinarith [le_abs_self (Real.log r)]
  filter_upwards [e1, eventually_ge_atTop ⌈2 / c₀ + 1 / d + 1 / η⌉₊ , eventually_ge_atTop 2]
    with r hlog hr hr2
  intro v hv δ hδ
  have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hr' : 2 / c₀ + 1 / d + 1 / η ≤ r := Nat.ceil_le.1 hr
  have hrd : 1 / (r : ℝ) < d ∧ 1 / (r : ℝ) ≤ η ∧ 2 ≤ c₀ * r := by
    have p1 : 0 < 2 / c₀ := by positivity
    have p2 : 0 < 1 / d := by positivity
    have p3 : 0 < 1 / η := by positivity
    refine ⟨(one_div_lt hrp hd).2 (by linarith), (one_div_le hrp hη).2 (by linarith), ?_⟩
    have := mul_le_mul_of_nonneg_left (show 2 / c₀ ≤ r by linarith) hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  set z := (r : ℂ) * v + δ with hz
  have hvS : v ∈ S := Or.inl hv
  have hnvS : -v ∈ S := Or.inr ⟨v, hv, rfl⟩
  have hST : S ⊆ T := self_subset_cthickening S
  have hmemT : ∀ {v' : ℂ}, v' ∈ S → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      v' + (t : ℂ) / r ∈ T ∧ |sinRate (v' + (t : ℂ) / r) - sinRate v'| ≤ ε / 4 := by
    intro v' hv' t ht
    have hn : dist (v' + (t : ℂ) / r) v' ≤ 1 / r := by
      rw [dist_eq, add_sub_cancel_left, norm_div, norm_real, Complex.norm_natCast, Real.norm_of_nonneg ht.1]
      exact div_le_div_of_nonneg_right ht.2 hrp.le
    have hm : v' + (t : ℂ) / r ∈ T := mem_cthickening_of_dist_le _ v' η S hv' (hn.trans hrd.2.1)
    refine ⟨hm, ?_⟩
    exact (le_of_lt (hd' _ hm _ (hST hv') (hn.trans_lt hrd.1)))
  have hstrip : ∀ {u : ℂ}, u ∈ T → (r : ℂ) * u ∈ levelStrip r ∧
      |((r : ℂ) * u).re| + c₀ * r ≤ r := by
    intro u hu
    have : |((r : ℂ) * u).re| = r * |u.re| := by simp [abs_mul]
    have := hc₀T u hu
    refine ⟨?_, by nlinarith⟩
    show |((r : ℂ) * u).re| < r
    nlinarith
  have hu : ∀ t : ℝ, ∀ v' : ℂ, (r : ℂ) * (v' + (t : ℂ) / r) = (r : ℂ) * v' + t := fun t v' => by
    field_simp
  have hlogbd : ∀ {v' : ℂ}, v' ∈ S → ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      1 / 2 ≤ ((r : ℂ) * v' + t).re →
      (r : ℂ) * v' + t ∈ levelStrip r ∧
      |(gammaLog r ((r : ℂ) * v' + t)).re - r * sinRate (v' + (t : ℂ) / r)| ≤ A + Real.log r := by
    intro v' hv' t ht hre
    obtain ⟨huT, -⟩ := hmemT hv' ht
    obtain ⟨hs1, -⟩ := hstrip huT
    have h := abs_re_gammaLog_sub_le hC₁ hJ hC₂ hrem hc₀ (hc₀T _ huT)
      ((hR _ huT).trans (le_abs_self R)) ((hH _ huT).trans (le_abs_self H)) hrd.2.2
      (by rw [← hu t v'] at hre; simpa using hre)
    rw [hu t v'] at hs1 h
    exact ⟨hs1, h⟩
  have hzstrip : z ∈ levelStrip r := by
    have := (hstrip (hmemT hvS hδ).1).1
    rwa [hu δ v] at this
  refine ⟨hzstrip, ?_⟩
  rcases le_or_gt (1 / 2) z.re with h | h
  · obtain ⟨-, hb⟩ := hlogbd hvS hδ h
    rw [invGamma_eq_exp hzstrip (mem_slitPlane_of_re_pos (by linarith)), norm_exp, neg_re]
    refine Real.exp_le_exp.2 ?_
    obtain ⟨-, hc⟩ := hmemT hvS hδ
    have := abs_le.1 hb
    have hc' := mul_le_mul_of_nonneg_left (abs_le.1 hc).1 hrp.le
    rw [← hz] at this
    nlinarith [Real.log_nonneg hr1]
  · have h1δ : (1 - δ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have e : (r : ℂ) * (-v) + ((1 - δ : ℝ) : ℂ) = 1 - z := by rw [hz]; push_cast; ring
    obtain ⟨hs, hb⟩ := hlogbd hnvS h1δ (by rw [e, sub_re, one_re]; linarith)
    rw [e] at hs hb
    have hre : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
    have hg := invGamma_mul_invGamma_one_sub hzstrip hs
    rw [invGamma_eq_exp hs (mem_slitPlane_of_re_pos hre), exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_ne_zero _)] at hg
    rw [hg, norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_exp]
    have hsin := norm_sin_le_exp ((Real.pi : ℂ) * z)
    have him : |((Real.pi : ℂ) * z).im| = Real.pi * r * |v.im| := by
      simp [hz, abs_mul, abs_of_pos Real.pi_pos]; ring
    rw [him] at hsin
    obtain ⟨-, hc⟩ := hmemT hnvS h1δ
    have hc' := mul_le_mul_of_nonneg_left (abs_le.1 hc).2 hrp.le
    have hb' := (abs_le.1 hb).2
    have hsym := sinRate_add_sinRate_neg v
    calc (r : ℝ) * ‖sin ((Real.pi : ℂ) * z)‖ / Real.pi ^ 2 * Real.exp (gammaLog r (1 - z)).re
        ≤ (r : ℝ) * Real.exp (Real.pi * r * |v.im|) / 1 * Real.exp (gammaLog r (1 - z)).re := by
          gcongr
          nlinarith [Real.pi_gt_three]
      _ = Real.exp (Real.log r + Real.pi * r * |v.im| + (gammaLog r (1 - z)).re) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hrp, div_one]
      _ ≤ Real.exp (r * (ε - sinRate v)) := by
          refine Real.exp_le_exp.2 ?_
          have : (r : ℝ) * sinRate (-v) = -(Real.pi * r * |v.im|) - r * sinRate v := by
            linear_combination (r : ℝ) * hsym
          nlinarith [Real.log_nonneg hr1]

end QuantumGroup.SixJAsymptotic
