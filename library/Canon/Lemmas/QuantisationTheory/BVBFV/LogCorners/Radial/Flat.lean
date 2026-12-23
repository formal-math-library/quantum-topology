/-
Terms vanishing to high order in the product of two scales.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Integral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Flat terms

Functions of a parameter and `r` that are, for positive `r`, sums of powers `r ^ M` times powers
of `log r` times smooth functions or radial integrals, and zero otherwise, are differentiable as
many times as `M` allows.

## Main definitions

* `QuantisationTheory.BVBFV.IsFlatTerm`: these functions.

## Main results

* `QuantisationTheory.BVBFV.IsFlatTerm.contDiff`: they are of class `C^k` if `k + 2 ≤ M`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV


variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `r ^ M log r ^ i` times `H` for positive `r`, zero otherwise. -/
def flatTerm (M i : ℕ) (H : P × ℝ → W) (y : P × ℝ) : W :=
  if 0 < y.2 then (y.2 ^ M * log y.2 ^ i) • H y else 0

/-- Sums of flat terms of order at least `M` of smooth functions and radial integrals. -/
inductive IsFlatTerm : ℕ → (P × ℝ → W) → Prop
  | smooth {M M' i : ℕ} {H : P × ℝ → W} :
      M ≤ M' → ContDiff ℝ ∞ H → IsFlatTerm M (flatTerm M' i H)
  | radial {M M' i q : ℕ} {R : ℝ} {f : P × ℝ × ℝ → W} :
      M ≤ M' → 0 < R → ContDiff ℝ ∞ f → VanishesOffSquare R f →
        IsFlatTerm M (flatTerm M' i (radialIntegral q f))
  | add {M : ℕ} {F G : P × ℝ → W} : IsFlatTerm M F → IsFlatTerm M G → IsFlatTerm M (F + G)

theorem IsFlatTerm.zero (M : ℕ) : IsFlatTerm M (0 : P × ℝ → W) := by
  have h := IsFlatTerm.smooth (M := M) (i := 0) (H := (0 : P × ℝ → W)) le_rfl contDiff_const
  have e : flatTerm M 0 (0 : P × ℝ → W) = 0 := by funext y; simp [flatTerm]
  rwa [e] at h

theorem IsFlatTerm.sum {M : ℕ} {α : Type*} (s : Finset α) {F : α → P × ℝ → W}
    (h : ∀ a ∈ s, IsFlatTerm M (F a)) : IsFlatTerm M (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsFlatTerm.zero M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem IsFlatTerm.const_smul {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) (c : ℝ) :
    IsFlatTerm M (c • F) := by
  induction hF with
  | @smooth M' i H hM hH =>
    have e : c • flatTerm M' i H = flatTerm M' i (c • H) := by
      funext y; by_cases hy : 0 < y.2 <;> simp [flatTerm, hy, smul_comm c]
    exact e ▸ .smooth hM (hH.const_smul c)
  | @radial M' i q R f hM hR hf hsup =>
    have e : c • flatTerm M' i (radialIntegral q f) =
        flatTerm M' i (radialIntegral q (c • f)) := by
      funext y
      by_cases hy : 0 < y.2
      · simp only [Pi.smul_apply, flatTerm, hy, if_true, radialIntegral, smul_comm _ c,
          integral_smul]
      · simp [flatTerm, hy]
    exact e ▸ .radial hM hR (hf.const_smul c) fun z a b h => by simp [hsup z a b h]
  | add _ _ h₁ h₂ => rw [smul_add]; exact h₁.add h₂

/-- A bound of `r ^ M log r ^ i` times a logarithmic bound, near zero. -/
theorem tendsto_mul_one_add_abs_log_pow (j : ℕ) :
    Tendsto (fun r : ℝ => r * (1 + |log r|) ^ j) (𝓝[>] 0) (𝓝 0) := by
  have hs : (-(1 : ℝ)) / (j + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have h1 : (fun r : ℝ => |log r| ^ (j : ℝ)) =o[𝓝[>] 0] fun r => r ^ (-(1 / 2) : ℝ) :=
    isLittleO_abs_log_rpow_rpow_nhdsGT_zero _ (by norm_num)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 + |log r|) ^ j ≤ 2 ^ j * (1 + r ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [h1.bound one_pos, self_mem_nhdsWithin] with r hr hr0
    rw [rpow_natCast, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (abs_nonneg _) _), abs_of_pos (rpow_pos_of_pos hr0 _)] at hr
    rcases le_total (|log r|) 1 with h | h
    · calc (1 + |log r|) ^ j ≤ (2 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (le_add_of_nonneg_right (rpow_nonneg (le_of_lt hr0) _))
    · calc (1 + |log r|) ^ j ≤ (2 * |log r|) ^ j :=
            pow_le_pow_left₀ (by positivity) (by linarith) j
        _ ≤ _ := by rw [mul_pow]; gcongr; linarith
  have hlim : Tendsto (fun r : ℝ => 2 ^ j * (r + r ^ (1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => 2 ^ j * (r + r ^ (1 / 2 : ℝ))) (𝓝 0)
        (𝓝 (2 ^ j * (0 + (0 : ℝ) ^ (1 / 2 : ℝ)))) :=
      Continuous.tendsto (continuous_const.mul (continuous_id.add
        (Real.continuous_rpow_const (by norm_num)))) 0
    rw [zero_rpow (by norm_num), add_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => by positivity) ?_ hlim
  filter_upwards [hev, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  refine (mul_le_mul_of_nonneg_left hr hr0.le).trans_eq ?_
  have : r * r ^ (-(1 / 2) : ℝ) = r ^ (1 / 2 : ℝ) := by
    rw [mul_comm, ← rpow_add_one hr0.ne']; norm_num
  linear_combination 2 ^ j * this

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- Near a compact set of parameters a flat term of order `M` is bounded by `r ^ M` times a power
of the logarithm. -/
theorem IsFlatTerm.exists_norm_le {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) {K : Set P}
    (hK : IsCompact K) : ∃ (C : ℝ) (j : ℕ), 0 ≤ C ∧ ∀ z ∈ K, ∀ r, |r| ≤ 1 →
      ‖F (z, r)‖ ≤ C * |r| ^ M * (1 + |log r|) ^ j := by
  induction hF with
  | @smooth M' i H hM hH =>
    obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := K ×ˢ Icc (-1) 1) hH.continuous.continuousOn
    refine ⟨max C 0, i, le_max_right _ _, fun z hz r hr => ?_⟩
    unfold flatTerm
    split_ifs with h
    · have h : (0 : ℝ) < r := h
      rw [norm_smul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_comm (max C 0), mul_assoc, mul_assoc]
      refine mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hr hM) ?_ (by positivity)
        (by positivity)
      rw [mul_comm]
      exact mul_le_mul ((hC (z, r) ⟨hz, abs_le.1 hr⟩).trans (le_max_left _ _))
        (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i) (by positivity)
        (le_max_right _ _)
    · rw [norm_zero]; positivity
  | @radial M' i q R f hM hR hf hsup =>
    obtain ⟨C, hC0, hC⟩ := exists_norm_radialIntegral_le q hf.continuous hsup hK
    refine ⟨C, i + (q + 1), hC0, fun z hz r hr => ?_⟩
    unfold flatTerm
    split_ifs with h
    · rw [norm_smul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, pow_add]
      calc |r| ^ M' * |log r| ^ i * ‖radialIntegral q f (z, r)‖
          ≤ |r| ^ M * (1 + |log r|) ^ i * (C * (1 + |log r|) ^ (q + 1)) :=
            mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hr hM)
              (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) i)
              (by positivity) (by positivity)) (hC z hz r h) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; positivity
  | @add F G _ _ h₁ h₂ =>
    obtain ⟨C₁, j₁, h₁0, h₁⟩ := h₁
    obtain ⟨C₂, j₂, h₂0, h₂⟩ := h₂
    refine ⟨C₁ + C₂, max j₁ j₂, add_nonneg h₁0 h₂0, fun z hz r hr => ?_⟩
    have h1l : (1 : ℝ) ≤ 1 + |log r| := le_add_of_nonneg_right (abs_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add (h₁ z hz r hr) (h₂ z hz r hr)).trans ?_)
    rw [add_mul, add_mul]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _

omit [FiniteDimensional ℝ P] in
/-- A flat term vanishes for `r ≤ 0`. -/
theorem IsFlatTerm.eq_zero {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) {y : P × ℝ}
    (hy : y.2 ≤ 0) : F y = 0 := by
  induction hF with
  | smooth => simp [flatTerm, not_lt.2 hy]
  | radial => simp [flatTerm, not_lt.2 hy]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- A flat term of order at least two has derivative zero at `r = 0`. -/
theorem IsFlatTerm.hasFDerivAt_zero {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) (hM : 2 ≤ M)
    (z₀ : P) : HasFDerivAt F (0 : P × ℝ →L[ℝ] W) (z₀, 0) := by
  have : ProperSpace P := FiniteDimensional.proper_real P
  obtain ⟨C, j, hC0, hC⟩ := hF.exists_norm_le (isCompact_closedBall z₀ 1)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < r → C * (r * (1 + |log r|) ^ j) ≤ ε := by
    have h := ((tendsto_mul_one_add_abs_log_pow j).const_mul C).eventually
      (eventually_le_nhds (by simpa using hε))
    exact eventually_nhdsWithin_iff.1 h
  obtain ⟨δ, hδ, hδt⟩ := Metric.eventually_nhds_iff.1 ht
  filter_upwards [Metric.ball_mem_nhds (z₀, (0 : ℝ)) (lt_min one_pos hδ)] with y hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hy
  have h1 : |y.2| ≤ 1 := (hy.2.trans_le (min_le_left _ _)).le
  have hK : y.1 ∈ Metric.closedBall z₀ 1 := (hy.1.trans_le (min_le_left _ _)).le
  rw [hF.eq_zero (y := (z₀, 0)) le_rfl]
  simp only [sub_zero, zero_apply]
  rcases le_or_gt y.2 0 with h0 | h0
  · rw [hF.eq_zero h0, norm_zero]; positivity
  have hle := hδt (y := y.2) (by simpa [Real.dist_eq] using hy.2.trans_le (min_le_right _ _)) h0
  have hn : |y.2| ≤ ‖y - (z₀, 0)‖ := by
    simpa [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (y - (z₀, (0 : ℝ)))
  calc ‖F y‖ ≤ C * |y.2| ^ M * (1 + |log y.2|) ^ j := hC y.1 hK y.2 h1
    _ ≤ C * |y.2| ^ 2 * (1 + |log y.2|) ^ j := by
      gcongr 1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) h1 hM) hC0
    _ = (C * (y.2 * (1 + |log y.2|) ^ j)) * |y.2| := by rw [abs_of_pos h0]; ring
    _ ≤ ε * ‖y - (z₀, 0)‖ := mul_le_mul hle hn (abs_nonneg _) hε.le

omit [FiniteDimensional ℝ P] in
/-- The derivative of `r ^ M log r ^ i`. -/
theorem hasFDerivAt_pow_mul_log_pow (M i : ℕ) {y : P × ℝ} (hy : 0 < y.2) :
    HasFDerivAt (fun x : P × ℝ => x.2 ^ M * log x.2 ^ i)
      ((M * y.2 ^ (M - 1) * log y.2 ^ i + y.2 ^ M * (i * log y.2 ^ (i - 1) * y.2⁻¹)) •
        ContinuousLinearMap.snd ℝ P ℝ) y :=
  (((hasDerivAt_pow M y.2).mul ((Real.hasDerivAt_log hy.ne').pow i)).comp_hasFDerivAt y
    hasFDerivAt_snd).congr_fderiv (by simp [mul_comm, mul_assoc])

/-- **Differentiation of flat terms.** -/
theorem IsFlatTerm.hasFDerivAt {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) {y : P × ℝ}
    (hy : 0 < y.2) : DifferentiableAt ℝ F y := by
  have hpos : ∀ᶠ x in 𝓝 y, 0 < x.2 :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds hy
  induction hF with
  | @smooth M' i H hM hH =>
    refine (((hasFDerivAt_pow_mul_log_pow M' i hy).differentiableAt).smul
      (hH.differentiable (by simp) y)).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with x hx
    simp [flatTerm, hx]
  | @radial M' i q R f hM hR hf hsup =>
    obtain ⟨L, hL, -⟩ := hasFDerivAt_radialIntegral q hR hf hsup hy
    refine (((hasFDerivAt_pow_mul_log_pow M' i hy).differentiableAt).smul
      hL.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hpos] with x hx
    simp [flatTerm, hx]
  | add _ _ h₁ h₂ => exact h₁.add h₂

/-- A flat term of order at least two is differentiable. -/
theorem IsFlatTerm.differentiable {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) (hM : 2 ≤ M) :
    Differentiable ℝ F := fun y => by
  rcases lt_trichotomy y.2 0 with h | h | h
  · refine (differentiableAt_const (0 : W)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with x hx
    exact hF.eq_zero hx.le
  · rw [show y = (y.1, (0 : ℝ)) from Prod.ext rfl h]
    exact (hF.hasFDerivAt_zero hM y.1).differentiableAt
  · exact hF.hasFDerivAt h

/-- The derivative of a flat term in a direction is a flat term of one order less. -/
theorem IsFlatTerm.exists_fderiv {M : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) (hM : 2 ≤ M)
    (v : P × ℝ) : IsFlatTerm (M - 1) fun y => fderiv ℝ F y v := by
  have key : ∀ {G D : P × ℝ → W}, IsFlatTerm M G → IsFlatTerm (M - 1) D →
      (∀ y : P × ℝ, 0 < y.2 → fderiv ℝ G y v = D y) → (fun y => fderiv ℝ G y v) = D := by
    intro G D hG hD h
    funext y
    rcases lt_trichotomy y.2 0 with h0 | h0 | h0
    · have e : G =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h0] with x hx
        exact hG.eq_zero hx.le
      simp [e.fderiv_eq, hD.eq_zero h0.le]
    · have e := (hG.hasFDerivAt_zero hM y.1).fderiv
      rw [show y = (y.1, (0 : ℝ)) from Prod.ext rfl h0]
      simp [e, hD.eq_zero (y := (y.1, 0)) le_rfl]
    · exact h y h0
  induction hF with
  | @smooth M' i H hMM hH =>
    have hdH : ContDiff ℝ ∞ fun x => fderiv ℝ H x v :=
      (hH.fderiv_right (by simp)).clm_apply contDiff_const
    have hflat : IsFlatTerm (M - 1) (flatTerm M' i (fun x => fderiv ℝ H x v) +
        (((M' : ℝ) * v.2) • flatTerm (M' - 1) i H +
          ((i : ℝ) * v.2) • flatTerm (M' - 1) (i - 1) H)) :=
      (IsFlatTerm.smooth (by omega) hdH).add (((IsFlatTerm.smooth (by omega) hH).const_smul _).add
        ((IsFlatTerm.smooth (by omega) hH).const_smul _))
    rw [key (.smooth hMM hH) hflat fun y hy => ?_]
    · exact hflat
    have e : flatTerm M' i H =ᶠ[𝓝 y] fun x => (x.2 ^ M' * log x.2 ^ i) • H x := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with x hx
      simp [flatTerm, show 0 < x.2 from hx]
    rw [e.fderiv_eq, ((hasFDerivAt_pow_mul_log_pow M' i hy).fun_smul
      (hH.differentiable (by simp) y).hasFDerivAt).fderiv]
    have hp : y.2 ^ M' * y.2⁻¹ = y.2 ^ (M' - 1) := by
      rw [← pow_sub_one_mul (show M' ≠ 0 by omega) y.2]; field_simp
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, flatTerm, hy, if_true, smul_eq_mul]
    rw [← hp]
    module
  | @radial M' i q R f hMM hR hf hsup =>
    set f₁ := fun x => fderiv ℝ f x (v.1, 0, 0)
    have hf₁ : ContDiff ℝ ∞ f₁ := (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hs₁ : VanishesOffSquare R f₁ := vanishesOffSquare_fderiv_apply hsup _
    have hflat : IsFlatTerm (M - 1) (flatTerm M' i (radialIntegral q f₁) +
        (flatTerm (M' - 1) i (radialIntegral q (radialDerivative f v.2)) +
        (((M' : ℝ) * v.2) • flatTerm (M' - 1) i (radialIntegral q f) +
          ((i : ℝ) * v.2) • flatTerm (M' - 1) (i - 1) (radialIntegral q f)))) :=
      (IsFlatTerm.radial (by omega) hR hf₁ hs₁).add
        ((IsFlatTerm.radial (by omega) hR (contDiff_radialDerivative hf v.2)
          (vanishesOffSquare_radialDerivative hsup v.2)).add
        (((IsFlatTerm.radial (by omega) hR hf hsup).const_smul _).add
          ((IsFlatTerm.radial (by omega) hR hf hsup).const_smul _)))
    rw [key (.radial hMM hR hf hsup) hflat fun y hy => ?_]
    · exact hflat
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_radialIntegral q hR hf hsup hy
    have e : flatTerm M' i (radialIntegral q f) =ᶠ[𝓝 y]
        fun x => (x.2 ^ M' * log x.2 ^ i) • radialIntegral q f x := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with x hx
      simp [flatTerm, show 0 < x.2 from hx]
    rw [e.fderiv_eq, ((hasFDerivAt_pow_mul_log_pow M' i hy).fun_smul hL).fderiv]
    have hp : y.2 ^ M' * y.2⁻¹ = y.2 ^ (M' - 1) := by
      rw [← pow_sub_one_mul (show M' ≠ 0 by omega) y.2]; field_simp
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, flatTerm, hy, if_true, smul_eq_mul,
      hLv, f₁]
    rw [← hp]
    module
  | @add F G hF hG h₁ h₂ =>
    rw [show (fun y => fderiv ℝ (F + G) y v) =
      (fun y => fderiv ℝ F y v) + fun y => fderiv ℝ G y v from funext fun y => by
        rw [fderiv_add (hF.differentiable hM y) (hG.differentiable hM y)]; simp]
    exact h₁.add h₂

/-- **Flat terms are smooth to the order allowed.** -/
theorem IsFlatTerm.contDiff {M k : ℕ} {F : P × ℝ → W} (hF : IsFlatTerm M F) (hk : k + 2 ≤ M) :
    ContDiff ℝ k F := by
  induction k generalizing M F with
  | zero => exact contDiff_zero.2 (hF.differentiable (by omega)).continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨hF.differentiable (by omega), fun h => absurd h (by simp),
      contDiff_clm_apply_iff.2 fun v => ih (hF.exists_fderiv (by omega) v) (by omega)⟩

end QuantisationTheory.BVBFV

end
