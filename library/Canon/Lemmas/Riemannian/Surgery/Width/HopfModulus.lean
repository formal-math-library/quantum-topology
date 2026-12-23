/-
The Hopf differential of an almost harmonic map is small in `L¹`.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.HopfSmall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From the Cauchy estimate to smallness

The radii of the Cauchy estimate are chosen here: a modulus `θ + ‖y‖ exp L` of translations
suffices when the right-hand side `h`, `k` times `1 + L` is small.  For a map with energy density
`e` one takes for the modulus the derivative of `Φ L/(L + e)`, which differs little from the Hopf
density `Φ` when the entropy is small.

## Main results

* `Riemannian.Width.exists_hopf_small`: smallness on the unit disc.
* `Riemannian.Width.setIntegral_norm_sub_translate_le`: the modulus of a differentiable function.
* `Riemannian.Width.modulus_of_near`: the modulus of a function near such a one.
* `Riemannian.Width.mul_div_add_le_entropy`: cutting off a large energy density costs little.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff
open StableMappingClass.Moduli

noncomputable section

namespace Riemannian.Width

/-- A bound on the logarithm in the Cauchy estimate for the radius `θ² exp (-L)`. -/
theorem log_one_add_le {θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 0 ≤ L) (n : ℕ) :
    Real.log (1 + 4 ^ (n + 1) / (θ ^ 2 * Real.exp (-L)) ^ 2) ≤
      4 * ((n : ℝ) + 1) + 2 * L + 8 / Real.sqrt θ := by
  set r := θ ^ 2 * Real.exp (-L) with hr
  have he : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hL)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := mul_le_one₀ (pow_le_one₀ hθ.le hθ1) (Real.exp_nonneg _) he
  have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hle : 1 + 4 ^ (n + 1) / r ^ 2 ≤ 2 * 4 ^ (n + 1) / r ^ 2 := by
    rw [le_div_iff₀ (by positivity), add_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith [pow_le_one₀ (n := 2) hr0.le hr1]
  refine (Real.log_le_log (by positivity) hle).trans ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow, hr, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hs := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (Real.sqrt θ)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_sqrt hθ.le] at hs
  push_cast
  rw [div_eq_mul_inv 8]
  nlinarith [n.cast_nonneg (α := ℝ), (by positivity : (0 : ℝ) ≤ (Real.sqrt θ)⁻¹)]

/-- **Smallness of the Hopf differential.**  If `∂̄F = ∂h + k` weakly, `∫ ‖F‖ ≤ E`, translating by
`y` moves `F` by at most `θ + ‖y‖ exp L` in `L¹` of the unit disc and
`(∫ ‖h‖ + ‖k‖) (1 + L) ≤ θ`, then `∫ ‖F‖` over the unit disc is small with `θ`. -/
theorem exists_hopf_small {η : ℝ} (hη : 0 < η) (E : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (F h k : ℂ → ℂ) (L : ℝ), Integrable F → Integrable h → Integrable k →
      0 ≤ L →
      (∀ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ x, F x * wirtingerBar ψ x = (∫ x, h x * wirtinger ψ x) - ∫ x, k x * ψ x) →
      ∫ x, ‖F x‖ ≤ E → (∫ x, (‖h x‖ + ‖k x‖)) * (1 + L) ≤ θ →
      (∀ y : ℂ, ‖y‖ ≤ 1 →
        ∫ z in closedBall (0 : ℂ) 1, ‖F z - F (z - y)‖ ≤ θ + ‖y‖ * Real.exp L) →
      ∫ z in closedBall (0 : ℂ) 1, ‖F z‖ ≤ η := by
  obtain ⟨C, hC, hest⟩ := exists_hopf_estimate
  set E' := max E 0 + 1
  have hE'0 : 0 < E' := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (C * E' / (η / 4))
  set n := m + 1
  have hn : C * (E' / n) ≤ η / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at hm
    push_cast [n]
    nlinarith
  set K : ℝ := 2 ^ n + 4 * ((n : ℝ) + 1) + 2 + 8 with hK
  have hlim : Tendsto (fun θ => 2 * θ + C * (E' * θ ^ 2 + K * Real.sqrt θ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous fun θ => 2 * θ + C * (E' * θ ^ 2 + K * Real.sqrt θ) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h.tendsto 0)
  obtain ⟨θ, hθs, hθ0, hθ1⟩ := ((hlim.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < η / 2))).and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (zero_lt_one' ℝ))))).exists
  replace hθ0 : 0 < θ := hθ0
  refine ⟨θ, hθ0, fun F h k L hF hh hk hL heq hFE hhk hmod => ?_⟩
  set δ := ∫ x, (‖h x‖ + ‖k x‖) with hδ
  have hδ0 : 0 ≤ δ := integral_nonneg fun x => by positivity
  have he : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hL)
  set s := θ * Real.exp (-L) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := mul_le_one₀ hθ1 (Real.exp_nonneg _) he
  have hkey := hest n F h k E' δ (2 * θ) (θ ^ 2 * Real.exp (-L)) s (by omega) (by positivity) hs0
    hs1 hF.integrableOn hh.integrableOn hk.integrableOn
    (fun ψ hψ hψ0 => heq ψ hψ (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) _)
      fun x hx => hψ0 x (not_le.1 fun hle => hx (mem_closedBall_zero_iff.2 hle))))
    ((setIntegral_le_integral hF.norm (.of_forall fun x => norm_nonneg _)).trans
      (hFE.trans ((le_max_left E 0).trans (le_add_of_nonneg_right zero_le_one))))
    (setIntegral_le_integral (hh.norm.add hk.norm) (.of_forall fun x => by positivity))
    (fun y hy => (hmod y (hy.trans hs1)).trans (by
      have h1 := mul_le_mul_of_nonneg_right hy (Real.exp_nonneg L)
      rw [hs, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
      linarith))
  have hq : (θ ^ 2 * Real.exp (-L)) ^ 2 / s ^ 2 = θ ^ 2 := by
    rw [hs]; field_simp
  rw [hq] at hkey
  have hl := log_one_add_le hθ0 hθ1 hL n
  have hsq : θ ≤ Real.sqrt θ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hδθ : δ ≤ θ := le_trans (le_mul_of_one_le_right hδ0 (by linarith)) hhk
  have hδK : δ * (2 ^ n + Real.log (1 + 4 ^ (n + 1) / (θ ^ 2 * Real.exp (-L)) ^ 2)) ≤
      K * Real.sqrt θ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) hδ0).trans ?_
    have h8 : δ * (8 / Real.sqrt θ) ≤ 8 * Real.sqrt θ := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc, Real.mul_self_sqrt hθ0.le]
      linarith
    have h2 : δ * (2 * L) ≤ 2 * Real.sqrt θ := by nlinarith
    have h1 : δ * (2 ^ n + 4 * ((n : ℝ) + 1)) ≤ (2 ^ n + 4 * ((n : ℝ) + 1)) * Real.sqrt θ := by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hδθ.trans hsq) (by positivity)
    rw [hK]
    nlinarith
  refine hkey.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hδK hC.le]

/-- The `L¹` modulus of translations of a differentiable function. -/
theorem setIntegral_norm_sub_translate_le {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∫ z in closedBall (0 : ℂ) 1, ‖g z - g (z - y)‖ ≤
      ‖y‖ * ∫ z in closedBall (0 : ℂ) 2, ‖fderiv ℝ g z‖ := by
  set B := closedBall (0 : ℂ) 1
  set D := fun z => ‖fderiv ℝ g z‖ with hD
  have hDc : Continuous D := (hg.continuous_fderiv one_ne_zero).norm
  have hseg : Continuous fun p : ℂ × ℝ => D (p.1 - p.2 • y) :=
    hDc.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hpt : ∀ z, ‖g z - g (z - y)‖ ≤ ‖y‖ * ∫ t in (0 : ℝ)..1, D (z - t • y) := fun z => by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g (z - t • y)) (fderiv ℝ g (z - t • y) (-y)) t := fun t _ => by
      have h : HasDerivAt (fun t : ℝ => z - t • y) (-y) t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_sub z
      exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
    have hc : Continuous fun t : ℝ => fderiv ℝ g (z - t • y) (-y) :=
      ((hg.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    simp only [zero_smul, sub_zero, one_smul] at h
    rw [← norm_neg, neg_sub, ← h, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one (hc.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hseg.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _) fun t _ => ?_
    rw [mul_comm]
    simpa using (fderiv ℝ g (z - t • y)).le_opNorm (-y)
  have hint : IntegrableOn (fun z => ∫ t in (0 : ℝ)..1, D (z - t • y)) B :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hseg 0 1).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  calc ∫ z in B, ‖g z - g (z - y)‖
      ≤ ∫ z in B, ‖y‖ * ∫ t in (0 : ℝ)..1, D (z - t • y) :=
        setIntegral_mono_on ((hg.continuous.sub (hg.continuous.comp
          (continuous_id.sub continuous_const))).norm.continuousOn.integrableOn_compact
            (isCompact_closedBall _ _)) (hint.const_mul _) measurableSet_closedBall fun z _ => hpt z
    _ ≤ ‖y‖ * ∫ z in closedBall (0 : ℂ) 2, D z := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        have hp : Integrable (fun p : ℂ × ℝ => D (p.1 - p.2 • y))
            ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
          rw [Measure.prod_restrict]
          exact (hseg.continuousOn.integrableOn_compact
            ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)).mono_set
              (prod_mono Subset.rfl Ioc_subset_Icc_self)
        rw [integral_integral_swap hp]
        refine (integral_mono_ae (g := fun _ => ∫ z in closedBall (0 : ℂ) 2, D z)
          hp.integral_prod_right (integrable_const _) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)).trans_eq (by simp)
        set w := t • y
        have hw : ‖w‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1.le]
          exact mul_le_one₀ ht.2 (norm_nonneg _) hy
        have hi2 : Integrable ((closedBall (0 : ℂ) 2).indicator D) :=
          (hDc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
            measurableSet_closedBall
        calc ∫ z in B, D (z - w) = ∫ z in B, (closedBall (0 : ℂ) 2).indicator D (z - w) :=
              setIntegral_congr_fun measurableSet_closedBall fun z hz => by
                rw [indicator_of_mem (mem_closedBall_zero_iff.2 _)]
                linarith [norm_sub_le z w, mem_closedBall_zero_iff.1 hz]
          _ ≤ ∫ z, (closedBall (0 : ℂ) 2).indicator D (z - w) :=
              setIntegral_le_integral (hi2.comp_sub_right w)
                (.of_forall fun z => indicator_nonneg (fun x _ => norm_nonneg _) _)
          _ = ∫ z in closedBall (0 : ℂ) 2, D z := by
              rw [integral_sub_right_eq_self ((closedBall (0 : ℂ) 2).indicator D),
                integral_indicator measurableSet_closedBall]

/-- A function near `g` on the disc of radius two has nearly the modulus of `g`. -/
theorem modulus_of_near {F g : ℂ → ℂ} (hF : IntegrableOn F (closedBall 0 2))
    (hg : IntegrableOn g (closedBall 0 2)) {θ : ℝ}
    (hFg : ∫ z in closedBall (0 : ℂ) 2, ‖F z - g z‖ ≤ θ) {y : ℂ} (hy : ‖y‖ ≤ 1) {a : ℝ}
    (ha : ∫ z in closedBall (0 : ℂ) 1, ‖g z - g (z - y)‖ ≤ a) :
    ∫ z in closedBall (0 : ℂ) 1, ‖F z - F (z - y)‖ ≤ 2 * θ + a := by
  set B := closedBall (0 : ℂ) 1
  set P := (closedBall (0 : ℂ) 2).indicator fun z => ‖F z - g z‖ with hP
  have hFgi : IntegrableOn (fun z => ‖F z - g z‖) (closedBall (0 : ℂ) 2) :=
    Integrable.norm (f := fun z => F z - g z) (Integrable.sub hF hg)
  have hPi : Integrable P := hFgi.integrable_indicator measurableSet_closedBall
  have hPle : ∫ z, P z ≤ θ := (integral_indicator measurableSet_closedBall).trans_le hFg
  have h12 : B ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hP0 : ∀ z, 0 ≤ P z := fun z => indicator_nonneg (fun x _ => norm_nonneg _) z
  have hshift : ∀ {f : ℂ → ℂ}, IntegrableOn f (closedBall 0 2) →
      IntegrableOn (fun z => f (z - y)) B := fun {f} hf => by
    refine ((hf.integrable_indicator measurableSet_closedBall).comp_sub_right y).integrableOn.congr_fun
      (fun z hz => indicator_of_mem (mem_closedBall_zero_iff.2 ?_) _) measurableSet_closedBall
    linarith [norm_sub_le z y, mem_closedBall_zero_iff.1 hz]
  have hd : IntegrableOn (fun z => ‖g z - g (z - y)‖) B :=
    Integrable.norm ((hg.mono_set h12).sub (hshift hg))
  have hP' : IntegrableOn (fun z => P (z - y)) B := (hPi.comp_sub_right y).integrableOn
  have hPB : IntegrableOn P B := hPi.integrableOn
  calc ∫ z in B, ‖F z - F (z - y)‖
      ≤ ∫ z in B, (P z + P (z - y) + ‖g z - g (z - y)‖) := by
        refine setIntegral_mono_on (Integrable.norm ((hF.mono_set h12).sub (hshift hF)))
          ((hPB.add hP').add hd) measurableSet_closedBall fun z hz => ?_
        rw [hP, indicator_of_mem (h12 hz), indicator_of_mem (mem_closedBall_zero_iff.2
          (by linarith [norm_sub_le z y, mem_closedBall_zero_iff.1 hz] : ‖z - y‖ ≤ 2))]
        have h := norm_sub_le_norm_sub_add_norm_sub (F z) (g z) (F (z - y))
        have h' := norm_sub_le_norm_sub_add_norm_sub (g z) (g (z - y)) (F (z - y))
        rw [norm_sub_rev (g (z - y)) (F (z - y))] at h'
        linarith
    _ ≤ 2 * θ + a := by
        have hPP : IntegrableOn (fun z => P z + P (z - y)) B := hPB.add hP'
        rw [integral_add hPP hd, integral_add hPB hP']
        have h1 := (setIntegral_le_integral (s := B) hPi (.of_forall hP0)).trans hPle
        have h2 := (setIntegral_le_integral (s := B) (hPi.comp_sub_right y)
          (.of_forall fun z => hP0 _)).trans ((integral_sub_right_eq_self P y).trans_le hPle)
        linarith

/-- Replacing an energy density `e` by `e L / (L + e)` loses little when the entropy is small
compared with `M` and `exp M` is small compared with `L`. -/
theorem mul_div_add_le_entropy {e L M : ℝ} (he : 0 ≤ e) (hL : 0 < L) (hM : 0 < M) :
    e * (e / (L + e)) ≤ e * Real.log (1 + e) / M + e * (Real.exp M / L) := by
  have hlog : 0 ≤ Real.log (1 + e) := Real.log_nonneg (by linarith)
  rcases le_total M (Real.log (1 + e)) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc e * (e / (L + e)) ≤ e * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) he
      _ ≤ e * Real.log (1 + e) / M := by
          rw [le_div_iff₀ hM, mul_one]; exact mul_le_mul_of_nonneg_left h he
  · refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ he)
    have h1 : 1 + e ≤ Real.exp M := (Real.log_le_iff_le_exp (by linarith)).1 h
    gcongr
    · linarith
    · linarith

end Riemannian.Width
