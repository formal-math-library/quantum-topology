/-
Interior estimates for the equation `w' = T w + η` with a symmetric operator.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interior estimates

Let `w' = T w + η` with a symmetric operator `T` on an inner product space.  With a cut-off function
the square mean of `T w` on an interval is bounded by those of `w` and `η` on a larger one, as for
an elliptic equation.  If the derivative solves an equation of the same kind, it is bounded
pointwise.

## Main results

* `SpectralFlow.hasDerivAt_inner_apply`: the derivative of `⟪w, T w⟫`.
* `SpectralFlow.exists_norm_deriv_le`: the bound for the derivative.
-/

open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}

/-- The derivative of `⟪w, T w⟫`, for continuous `T w`. -/
theorem hasDerivAt_inner_apply (hT : T.IsSymmetric) {w : ℝ → S} {w' : S} {s : ℝ}
    (hw : HasDerivAt w w' s) (hc : ContinuousAt (fun s => T (w s)) s) :
    HasDerivAt (fun s => ⟪w s, T (w s)⟫) (2 * ⟪w', T (w s)⟫) s := by
  rw [hasDerivAt_iff_tendsto_slope] at hw ⊢
  have h1 : Tendsto (fun σ => ⟪slope w s σ, T (w σ) + T (w s)⟫) (𝓝[≠] s)
      (𝓝 ⟪w', T (w s) + T (w s)⟫) :=
    hw.inner ((hc.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)
  have e : ⟪w', T (w s) + T (w s)⟫ = 2 * ⟪w', T (w s)⟫ := by rw [inner_add_right]; ring
  rw [e] at h1
  refine h1.congr fun σ => ?_
  have h2 : ⟪w σ, T (w s)⟫ = ⟪w s, T (w σ)⟫ := by rw [← hT, real_inner_comm]
  simp only [slope, vsub_eq_sub, real_inner_smul_left, inner_sub_left, inner_add_right, smul_eq_mul,
    h2]
  ring

/-- The square mean of `T w` with a cut-off function. -/
theorem integral_sq_norm_apply_le (hT : T.IsSymmetric) {w η : ℝ → S} {χ χ' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hw : ∀ s ∈ Icc a b, HasDerivAt w (T (w s) + η s) s)
    (hc : ∀ s ∈ Icc a b, ContinuousAt (fun s => T (w s)) s) (hη : ContinuousOn η (Icc a b))
    (hχ : ∀ s, HasDerivAt χ (χ' s) s) (hχ' : Continuous χ') (ha : χ a = 0) (hb : χ b = 0) :
    ∫ s in a..b, ‖χ s • T (w s)‖ ^ 2 ≤ ∫ s in a..b, ‖χ' s • w s + χ s • η s‖ ^ 2 := by
  have hcχ : Continuous χ := continuous_iff_continuousAt.2 fun s => (hχ s).continuousAt
  have hcw : ContinuousOn w (Icc a b) := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have hcT : ContinuousOn (fun s => T (w s)) (Icc a b) := fun s hs =>
    (hc s hs).continuousWithinAt
  have hd : ∀ s ∈ uIcc a b, HasDerivAt (fun s => χ s ^ 2 * ⟪w s, T (w s)⟫)
      (2 * ⟪χ' s • w s + χ s • η s, χ s • T (w s)⟫ + 2 * ‖χ s • T (w s)‖ ^ 2) s := fun s hs => by
    rw [uIcc_of_le hab] at hs
    have h1 := ((hχ s).pow 2).mul (hasDerivAt_inner_apply hT (hw s hs) (hc s hs))
    refine h1.congr_deriv ?_
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.pow_apply]
    push_cast
    ring
  have i1 : IntervalIntegrable (fun s => ‖χ s • T (w s)‖ ^ 2) volume a b :=
    (((hcχ.continuousOn.smul hcT).norm.pow 2)).intervalIntegrable_of_Icc hab
  have hcd : ContinuousOn (fun s => χ' s • w s + χ s • η s) (Icc a b) :=
    (hχ'.continuousOn.smul hcw).add (hcχ.continuousOn.smul hη)
  have i2 : IntervalIntegrable (fun s => ‖χ' s • w s + χ s • η s‖ ^ 2) volume a b :=
    (hcd.norm.pow 2).intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable (fun s => ⟪χ' s • w s + χ s • η s, χ s • T (w s)⟫) volume a b :=
    (hcd.inner (hcχ.continuousOn.smul hcT)).intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((i3.const_mul 2).add (i1.const_mul 2))
  rw [ha, hb, intervalIntegral.integral_add (i3.const_mul 2) (i1.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have h2 : -∫ s in a..b, ⟪χ' s • w s + χ s • η s, χ s • T (w s)⟫ ≤
      (∫ s in a..b, ‖χ' s • w s + χ s • η s‖ ^ 2) / 2 + (∫ s in a..b, ‖χ s • T (w s)‖ ^ 2) / 2 := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_div, ← intervalIntegral.integral_add (i2.div_const 2)
        (i1.div_const 2)]
    refine intervalIntegral.integral_mono_on hab i3.neg ((i2.div_const 2).add (i1.div_const 2))
      fun s _ => ?_
    have h3 := (neg_le_abs _).trans (abs_real_inner_le_norm (χ' s • w s + χ s • η s)
      (χ s • T (w s)))
    nlinarith [sq_nonneg (‖χ' s • w s + χ s • η s‖ - ‖χ s • T (w s)‖)]
  linarith

/-- The square mean of the derivative on an interval, from bounds on a larger one. -/
theorem integral_sq_norm_deriv_le (hT : T.IsSymmetric) {w η : ℝ → S} {c M : ℝ}
    (hw : ∀ s ∈ Icc (c - 2) (c + 2), HasDerivAt w (T (w s) + η s) s)
    (hc : ∀ s ∈ Icc (c - 2) (c + 2), ContinuousAt (fun s => T (w s)) s)
    (hη : ContinuousOn η (Icc (c - 2) (c + 2))) (hM : ∀ s ∈ Icc (c - 2) (c + 2), ‖w s‖ ≤ M)
    (hM' : ∀ s ∈ Icc (c - 2) (c + 2), ‖η s‖ ≤ M) :
    ∫ s in (c - 1)..(c + 1), ‖T (w s) + η s‖ ^ 2 ≤ 61 * M ^ 2 := by
  have hχ : ∀ s, HasDerivAt (fun s => 4 - (s - c) ^ 2) (-(2 * (s - c))) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const c).pow 2).const_sub 4
  have h := integral_sq_norm_apply_le hT (by linarith) hw hc hη hχ (by fun_prop) (by ring)
    (by ring)
  have hcT : ContinuousOn (fun s => T (w s)) (Icc (c - 2) (c + 2)) := fun s hs =>
    (hc s hs).continuousWithinAt
  have hcw : ContinuousOn w (Icc (c - 2) (c + 2)) := fun s hs =>
    (hw s hs).continuousAt.continuousWithinAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c ⟨by linarith, by linarith⟩)
  have h1 : ∫ s in (c - 2)..(c + 2), ‖-(2 * (s - c)) • w s + (4 - (s - c) ^ 2) • η s‖ ^ 2 ≤
      256 * M ^ 2 := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 64 * M ^ 2) fun s hs => ?_).trans_eq ?_)
    · rw [uIoc_of_le (by linarith)] at hs
      have hs' : s ∈ Icc (c - 2) (c + 2) := Ioc_subset_Icc_self hs
      have e1 : |-(2 * (s - c))| ≤ 4 := by
        rw [abs_le]
        constructor <;> linarith [hs'.1, hs'.2]
      have e2 : |4 - (s - c) ^ 2| ≤ 4 := by
        rw [abs_le]
        constructor <;> nlinarith [hs'.1, hs'.2, sq_nonneg (s - c)]
      have e3 : ‖-(2 * (s - c)) • w s + (4 - (s - c) ^ 2) • η s‖ ≤ 8 * M := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have := mul_le_mul e1 (hM s hs') (norm_nonneg _) (by norm_num)
        have := mul_le_mul e2 (hM' s hs') (norm_nonneg _) (by norm_num)
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (-(2 * (s - c)) • w s + (4 - (s - c) ^ 2) • η s)]
    · rw [abs_of_nonneg (by linarith)]
      ring
  have hsub : Icc (c - 1) (c + 1) ⊆ Icc (c - 2) (c + 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have i1 : IntervalIntegrable (fun s => ‖(4 - (s - c) ^ 2) • T (w s)‖ ^ 2) volume (c - 2)
      (c + 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact (ContinuousOn.smul (by fun_prop) hcT).norm.pow 2
  have i2 : IntervalIntegrable (fun s => ‖T (w s) + η s‖ ^ 2) volume (c - 1) (c + 1) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact ((hcT.add hη).mono hsub).norm.pow 2
  have h2 : ∫ s in (c - 1)..(c + 1), ‖(4 - (s - c) ^ 2) • T (w s)‖ ^ 2 ≤ 256 * M ^ 2 :=
    (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (ae_of_all _ fun s => sq_nonneg _) i1).trans (h.trans h1)
  have i3 : IntervalIntegrable (fun s => ‖(4 - (s - c) ^ 2) • T (w s)‖ ^ 2) volume (c - 1)
      (c + 1) := i1.mono_set (by rwa [uIcc_of_le (by linarith), uIcc_of_le (by linarith)])
  have h3 := intervalIntegral.integral_mono_on (by linarith) i2
    ((i3.const_mul (2 / 9)).add (intervalIntegrable_const (c := 2 * M ^ 2)))
    (g := fun s => 2 / 9 * ‖(4 - (s - c) ^ 2) • T (w s)‖ ^ 2 + 2 * M ^ 2) fun s hs => ?_
  · rw [intervalIntegral.integral_add (i3.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h3
    nlinarith [sq_nonneg M]
  · have e1 : 3 ≤ 4 - (s - c) ^ 2 := by nlinarith [hs.1, hs.2]
    have e2 : 3 * ‖T (w s)‖ ≤ ‖(4 - (s - c) ^ 2) • T (w s)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
    have e3 := norm_add_le (T (w s)) (η s)
    have e4 := hM' s (hsub hs)
    have e5 := norm_nonneg (T (w s))
    have e6 := norm_nonneg (η s)
    have e7 : 9 * ‖T (w s)‖ ^ 2 ≤ ‖(4 - (s - c) ^ 2) • T (w s)‖ ^ 2 := by nlinarith
    have e8 : ‖T (w s) + η s‖ ^ 2 ≤ (‖T (w s)‖ + ‖η s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) e3 2
    nlinarith [sq_nonneg (‖T (w s)‖ - ‖η s‖)]

/-- **The bound for the derivative**, if it solves an equation of the same kind. -/
theorem norm_deriv_le (hT : T.IsSymmetric) {w w₁ η η₁ : ℝ → S} {c M L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ s ∈ Icc (c - 2) (c + 2), HasDerivAt w (w₁ s) s)
    (he : ∀ s ∈ Icc (c - 2) (c + 2), w₁ s = T (w s) + η s)
    (hw₁ : ∀ s ∈ Icc (c - 2) (c + 2), HasDerivAt w₁ (T (w₁ s) + η₁ s) s)
    (hc : ∀ s ∈ Icc (c - 2) (c + 2), ContinuousAt (fun s => T (w s)) s)
    (hc₁ : ∀ s ∈ Icc (c - 2) (c + 2), ContinuousAt (fun s => T (w₁ s)) s)
    (hη : ContinuousOn η (Icc (c - 2) (c + 2))) (hη₁ : ContinuousOn η₁ (Icc (c - 2) (c + 2)))
    (hM : ∀ s ∈ Icc (c - 2) (c + 2), ‖w s‖ ≤ M) (hM' : ∀ s ∈ Icc (c - 2) (c + 2), ‖η s‖ ≤ M)
    (hM₁ : ∀ s ∈ Icc (c - 2) (c + 2), ‖η₁ s‖ ≤ M + L * ‖w₁ s‖) : ‖w₁ c‖ ≤ 12 * (3 + L) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c ⟨by linarith, by linarith⟩)
  have hsub : Icc (c - 1) (c + 1) ⊆ Icc (c - 2) (c + 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hcw : ContinuousOn w₁ (Icc (c - 1) (c + 1)) := fun s hs =>
    (hw₁ s (hsub hs)).continuousAt.continuousWithinAt
  have hcT : ContinuousOn (fun s => T (w₁ s)) (Icc (c - 1) (c + 1)) := fun s hs =>
    (hc₁ s (hsub hs)).continuousWithinAt
  -- the square mean
  have h1 : ∫ s in (c - 1)..(c + 1), ‖w₁ s‖ ^ 2 ≤ 61 * M ^ 2 := by
    refine (intervalIntegral.integral_congr fun s hs => ?_).trans_le (integral_sq_norm_deriv_le hT
      (fun s hs => (he s hs) ▸ hw s hs) hc hη hM hM')
    rw [uIcc_of_le (by linarith)] at hs
    exact congrArg (‖·‖ ^ 2) (he s (hsub hs))
  have i1 : IntervalIntegrable (fun s => ‖w₁ s‖ ^ 2) volume (c - 1) (c + 1) :=
    (hcw.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hχ : ∀ s, HasDerivAt (fun s => 1 - (s - c) ^ 2) (-(2 * (s - c))) s := fun s => by
    simpa using (((hasDerivAt_id s).sub_const c).pow 2).const_sub 1
  have h2 := integral_sq_norm_apply_le hT (by linarith) (fun s hs => hw₁ s (hsub hs))
    (fun s hs => hc₁ s (hsub hs)) (hη₁.mono hsub) hχ (by fun_prop) (by ring) (by ring)
  have i2 : IntervalIntegrable (fun s => ‖(1 - (s - c) ^ 2) • T (w₁ s)‖ ^ 2) volume (c - 1)
      (c + 1) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact (ContinuousOn.smul (by fun_prop) hcT).norm.pow 2
  have i3 : IntervalIntegrable (fun s => ‖-(2 * (s - c)) • w₁ s + (1 - (s - c) ^ 2) • η₁ s‖ ^ 2)
      volume (c - 1) (c + 1) := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact ((ContinuousOn.smul (by fun_prop) hcw).add
      (ContinuousOn.smul (by fun_prop) (hη₁.mono hsub))).norm.pow 2
  have hχ1 : ∀ s ∈ Icc (c - 1) (c + 1), 0 ≤ 1 - (s - c) ^ 2 ∧ 1 - (s - c) ^ 2 ≤ 1 ∧
      |-(2 * (s - c))| ≤ 2 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (s - c)], by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]⟩
  have h3 : ∫ s in (c - 1)..(c + 1), ‖(1 - (s - c) ^ 2) • T (w₁ s)‖ ^ 2 ≤
      2 * (2 + L) ^ 2 * (61 * M ^ 2) + 4 * M ^ 2 := by
    refine h2.trans ((intervalIntegral.integral_mono_on (by linarith) i3
      ((i1.const_mul (2 * (2 + L) ^ 2)).add (intervalIntegrable_const (c := 2 * M ^ 2)))
      (g := fun s => 2 * (2 + L) ^ 2 * ‖w₁ s‖ ^ 2 + 2 * M ^ 2) fun s hs => ?_).trans ?_)
    · obtain ⟨e1, e2, e3⟩ := hχ1 s hs
      have e4 : ‖-(2 * (s - c)) • w₁ s + (1 - (s - c) ^ 2) • η₁ s‖ ≤ (2 + L) * ‖w₁ s‖ + M := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg e1]
        have h4 := mul_le_mul_of_nonneg_right e3 (norm_nonneg (w₁ s))
        have h5 := mul_le_mul e2 (hM₁ s (hsub hs)) (norm_nonneg _) zero_le_one
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) e4 2).trans ?_
      nlinarith [sq_nonneg ((2 + L) * ‖w₁ s‖ - M)]
    · rw [intervalIntegral.integral_add (i1.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (2 + L) ^ 2)]
  -- the value
  have hd : ∀ s ∈ uIcc (c - 1) c, HasDerivAt (fun s => (1 - (s - c) ^ 2) ^ 2 * ‖w₁ s‖ ^ 2)
      (2 * (1 - (s - c) ^ 2) * -(2 * (s - c)) * ‖w₁ s‖ ^ 2 + 2 * (1 - (s - c) ^ 2) ^ 2 *
        ⟪w₁ s, T (w₁ s) + η₁ s⟫) s := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    have h4 := ((hχ s).pow 2).mul (hw₁ s ⟨by linarith [hs.1], by linarith [hs.2]⟩).norm_sq
    refine h4.congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hsub' : Icc (c - 1) c ⊆ Icc (c - 1) (c + 1) := Icc_subset_Icc le_rfl (by linarith)
  have i4 : IntervalIntegrable (fun s => 2 * (1 - (s - c) ^ 2) * -(2 * (s - c)) * ‖w₁ s‖ ^ 2 +
      2 * (1 - (s - c) ^ 2) ^ 2 * ⟪w₁ s, T (w₁ s) + η₁ s⟫) volume (c - 1) c := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) (ContinuousOn.mono ?_ hsub')
    exact (ContinuousOn.mul (by fun_prop) (hcw.norm.pow 2)).add
      (ContinuousOn.mul (by fun_prop) (hcw.inner (hcT.add (hη₁.mono hsub))))
  have i5 : IntervalIntegrable (fun s => (6 + 2 * L) * ‖w₁ s‖ ^ 2 + M ^ 2 +
      ‖(1 - (s - c) ^ 2) • T (w₁ s)‖ ^ 2) volume (c - 1) (c + 1) :=
    ((i1.const_mul _).add intervalIntegrable_const).add i2
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd i4
  have h5 := intervalIntegral.integral_mono_on (by linarith) i4 (i5.mono_set (by
    rwa [uIcc_of_le (by linarith), uIcc_of_le (by linarith)])) fun s hs => ?_
  · have h6 := h5.trans (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ fun s => by positivity) i5)
    rw [h4, intervalIntegral.integral_add ((i1.const_mul _).add intervalIntegrable_const) i2,
      intervalIntegral.integral_add (i1.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h6
    refine le_of_sq_le_sq ?_ (by positivity)
    have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 + 2 * L)
    norm_num at h6
    nlinarith [mul_nonneg hL (sq_nonneg M), mul_nonneg (sq_nonneg L) (sq_nonneg M), sq_nonneg M]
  · obtain ⟨e1, e2, e3⟩ := hχ1 s (hsub' hs)
    have e4 := hM₁ s (hsub (hsub' hs))
    have e5 : ‖(1 - (s - c) ^ 2) • T (w₁ s)‖ = (1 - (s - c) ^ 2) * ‖T (w₁ s)‖ := by
      rw [norm_smul, Real.norm_of_nonneg e1]
    have e6 := real_inner_le_norm (w₁ s) (T (w₁ s))
    have e7 := real_inner_le_norm (w₁ s) (η₁ s)
    rw [e5, inner_add_right]
    generalize 1 - (s - c) ^ 2 = p at *
    generalize -(2 * (s - c)) = q at *
    generalize ⟪w₁ s, T (w₁ s)⟫ = a at *
    generalize ⟪w₁ s, η₁ s⟫ = b at *
    have x0 := norm_nonneg (w₁ s)
    have y0 := norm_nonneg (T (w₁ s))
    generalize ‖w₁ s‖ = x at *
    generalize ‖T (w₁ s)‖ = y at *
    have hq : p * q ≤ 1 * 2 := (mul_le_mul_of_nonneg_left (le_abs_self q) e1).trans
      (mul_le_mul e2 e3 (abs_nonneg q) zero_le_one)
    have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ e1 e2
    have t1 : 2 * p * q * x ^ 2 ≤ 4 * x ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg x)]
    have t2 : 2 * p ^ 2 * a ≤ x ^ 2 + (p * y) ^ 2 := by
      have : p ^ 2 * a ≤ p ^ 2 * (x * y) := mul_le_mul_of_nonneg_left e6 (sq_nonneg p)
      linarith [sq_nonneg (p * x - p * y), mul_le_mul_of_nonneg_right hp2 (sq_nonneg x)]
    have t3 : 2 * p ^ 2 * b ≤ x ^ 2 + M ^ 2 + 2 * L * x ^ 2 := by
      have h8 : b ≤ x * (M + L * x) := e7.trans (mul_le_mul_of_nonneg_left e4 x0)
      have h9 : p ^ 2 * b ≤ p ^ 2 * (x * (M + L * x)) := mul_le_mul_of_nonneg_left h8 (sq_nonneg p)
      have h10 : p ^ 2 * (x * (M + L * x)) ≤ x * (M + L * x) :=
        mul_le_of_le_one_left (by positivity) hp2
      linarith [sq_nonneg (x - M)]
    linarith

end SpectralFlow
