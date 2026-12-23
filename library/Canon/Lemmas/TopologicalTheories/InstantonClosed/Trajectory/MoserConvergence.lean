/-
Limits of integrals of functions bounded in square mean.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.PowerRenormalisation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Passing to the limit in a weighted inequality

If nonnegative functions converge almost everywhere with bounded squares in mean, the integrals
of their compositions with a function of growth three halves converge.

## Main results

* `FarTopology.InstantonClosed.tendsto_integral_mul_comp`: the convergence.
* `FarTopology.InstantonClosed.tendsto_integral_mul_comp_mul`: the same against functions which
  converge in mean.
-/

open Set Filter MeasureTheory Real
open scoped Topology

noncomputable section

namespace FarTopology.InstantonClosed

/-- The primitive of the weight is continuous on the nonnegative numbers. -/
theorem continuousOn_powerPrimitive {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ContinuousOn (powerPrimitive l k) (Ici 0) := fun _ hv =>
  (hasDerivAt_powerPrimitive hl hv).continuousAt.continuousWithinAt

/-- The weight is continuous on the nonnegative numbers. -/
theorem continuousOn_powerWeight {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ContinuousOn (powerWeight l k) (Ici 0) := fun _ hv =>
  (hasDerivAt_powerWeight hl hv).continuousAt.continuousWithinAt

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- A function of growth three halves differs from itself cut off at the height `L` by at most
`v² / √L`. -/
theorem abs_sub_min_le {F : ℝ → ℝ} {C L v : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L) (hv : 0 ≤ v)
    (hF : ∀ w, 0 ≤ w → |F w| ≤ C * (1 + w * √w)) :
    |F v - F (min v L)| ≤ 4 * C / √L * v ^ 2 := by
  have hs : 0 < √L := sqrt_pos.2 (by linarith)
  rcases le_total v L with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    positivity
  rw [min_eq_right h]
  have hv1 : 1 ≤ v := hL.trans h
  have hsv : √L ≤ √v := sqrt_le_sqrt h
  have h1 : 1 ≤ v * √v := one_le_mul_of_one_le_of_one_le hv1 (one_le_sqrt.2 hv1)
  have h2 : L * √L ≤ v * √v := mul_le_mul h hsv hs.le hv
  have h3 : v * √v ≤ v ^ 2 / √L := by
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left hsv (mul_nonneg hv (sqrt_nonneg v)), mul_self_sqrt hv]
  calc |F v - F L| ≤ |F v| + |F L| := abs_sub _ _
    _ ≤ C * (1 + v * √v) + C * (1 + L * √L) := add_le_add (hF v hv) (hF L (by linarith))
    _ ≤ C * (4 * (v * √v)) := by nlinarith
    _ ≤ C * (4 * (v ^ 2 / √L)) := by gcongr
    _ = 4 * C / √L * v ^ 2 := by ring

/-- **Convergence below the square.**  The squares of the functions are bounded in mean against
`|g|`, the function `F` grows like the power three halves. -/
theorem tendsto_integral_mul_comp [IsFiniteMeasure ν] {g f : α → ℝ} {fn : ℕ → α → ℝ}
    {F : ℝ → ℝ} {C Γ B : ℝ} (hC : 0 ≤ C) (hg : AEStronglyMeasurable g ν)
    (hgb : ∀ p, |g p| ≤ Γ) (hfn : ∀ n, AEStronglyMeasurable (fn n) ν)
    (hfn0 : ∀ n p, 0 ≤ fn n p) (hf0 : ∀ p, 0 ≤ f p)
    (hlim : ∀ᵐ p ∂ν, Tendsto (fun n => fn n p) atTop (𝓝 (f p)))
    (hf2 : Integrable (fun p => f p ^ 2) ν)
    (hB : ∀ᶠ n in atTop, Integrable (fun p => |g p| * fn n p ^ 2) ν ∧
      ∫ p, |g p| * fn n p ^ 2 ∂ν ≤ B)
    (hFc : ContinuousOn F (Ici 0)) (hF : ∀ v, 0 ≤ v → |F v| ≤ C * (1 + v * √v)) :
    Tendsto (fun n => ∫ p, g p * F (fn n p) ∂ν) atTop (𝓝 (∫ p, g p * F (f p) ∂ν)) := by
  have hfm : AEStronglyMeasurable f ν := aestronglyMeasurable_of_tendsto_ae atTop hfn hlim
  have hFc' : Continuous fun v => F (max v 0) :=
    hFc.comp_continuous (continuous_id.max continuous_const) fun v => le_max_right v 0
  have hFm : ∀ {w : α → ℝ}, AEStronglyMeasurable w ν → (∀ p, 0 ≤ w p) →
      AEStronglyMeasurable (fun p => g p * F (w p)) ν := fun {w} hw hw0 =>
    hg.mul ((hFc'.comp_aestronglyMeasurable hw).congr (Eventually.of_forall fun p => by
      simp [max_eq_left (hw0 p)]))
  have hint : ∀ {w : α → ℝ}, AEStronglyMeasurable w ν → (∀ p, 0 ≤ w p) →
      Integrable (fun p => |g p| * w p ^ 2) ν → Integrable (fun p => g p * F (w p)) ν := by
    intro w hw hw0 hi
    refine ((integrable_const (C * (2 * Γ))).add (hi.const_mul C)).mono' (hFm hw hw0)
      (Eventually.of_forall fun p => ?_)
    have h1 : w p * √(w p) ≤ 1 + w p ^ 2 := by
      nlinarith [mul_self_sqrt (hw0 p), sq_nonneg (√(w p) - 1), sqrt_nonneg (w p),
        mul_nonneg (hw0 p) (sq_nonneg (√(w p) - 1))]
    simp only [norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left (hF _ (hw0 p)) (abs_nonneg (g p)), hgb p,
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hC (abs_nonneg (g p))), hw0 p, sqrt_nonneg (w p)]
  have hJi : Integrable (fun p => |g p| * f p ^ 2) ν :=
    hf2.bdd_mul (c := Γ) (continuous_abs.comp_aestronglyMeasurable hg)
      (Eventually.of_forall fun p => by simpa using hgb p)
  set J := ∫ p, |g p| * f p ^ 2 ∂ν
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set D := 4 * C * (|B| + |J| + 1) with hD
  set L := (2 * D / ε) ^ 2 + 1 with hLdef
  have hD0 : 0 ≤ D := by positivity
  have hL : 1 ≤ L := by simp [hLdef, sq_nonneg]
  have hsL : 0 < √L := sqrt_pos.2 (by linarith)
  have hDL : D / √L < ε / 2 := by
    have h1 : 2 * D / ε < √L := by
      rw [lt_sqrt (by positivity), hLdef]
      linarith
    rw [div_lt_iff₀ hsL]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hcut : Tendsto (fun n => ∫ p, g p * F (min (fn n p) L) ∂ν) atTop
      (𝓝 (∫ p, g p * F (min (f p) L) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Γ * (C * (1 + L * √L)))
      (fun n => hFm ((hfn n).inf aestronglyMeasurable_const) fun p =>
        le_min (hfn0 n p) (by linarith))
      (integrable_const _) (fun n => Eventually.of_forall fun p => ?_) ?_
    · rw [norm_eq_abs, abs_mul]
      have hm : 0 ≤ min (fn n p) L := le_min (hfn0 n p) (by linarith)
      refine mul_le_mul (hgb p) ((hF _ hm).trans ?_) (abs_nonneg _)
        ((abs_nonneg _).trans (hgb p))
      gcongr <;> exact min_le_right _ _
    · filter_upwards [hlim] with p hp
      refine tendsto_const_nhds.mul ?_
      refine (hFc _ (le_min (hf0 p) (by linarith) : 0 ≤ min (f p) L)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp.min tendsto_const_nhds, ?_⟩)
      exact Eventually.of_forall fun n => le_min (hfn0 n p) (by linarith)
  have hnear : ∀ {w : α → ℝ} {b : ℝ}, AEStronglyMeasurable w ν → (∀ p, 0 ≤ w p) →
      Integrable (fun p => |g p| * w p ^ 2) ν → ∫ p, |g p| * w p ^ 2 ∂ν ≤ b →
      |(∫ p, g p * F (w p) ∂ν) - ∫ p, g p * F (min (w p) L) ∂ν| ≤ 4 * C / √L * b := by
    intro w b hw hw0 hi hb
    have hm : ∀ p, 0 ≤ min (w p) L := fun p => le_min (hw0 p) (by linarith)
    have hmm : AEStronglyMeasurable (fun p => min (w p) L) ν := hw.inf aestronglyMeasurable_const
    have hi2 : Integrable (fun p => |g p| * min (w p) L ^ 2) ν :=
      hi.mono' ((continuous_abs.comp_aestronglyMeasurable hg).mul (hmm.pow 2))
        (Eventually.of_forall fun p => by
          rw [norm_eq_abs, abs_mul, abs_abs, abs_pow, abs_of_nonneg (hm p)]
          gcongr
          · exact hm p
          · exact min_le_left _ _)
    rw [← integral_sub (hint hw hw0 hi) (hint hmm hm hi2)]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hint hw hw0 hi).sub
      (hint hmm hm hi2)).abs (hi.const_mul (4 * C / √L)) fun p => ?_).trans ?_)
    · simp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (abs_sub_min_le hC hL (hw0 p) hF) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hB.and (hcut.eventually (Metric.ball_mem_nhds _ (half_pos hε))))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hi, hb⟩, hc⟩ := hN n hn
  simp only [Real.dist_eq] at hc ⊢
  have h1 := abs_le.1 (hnear (hfn n) (hfn0 n) hi hb)
  have h2 := abs_le.1 (hnear hfm hf0 hJi le_rfl)
  have h3 := abs_lt.1 hc
  have h4 : 4 * C / √L * B + 4 * C / √L * J ≤ D / √L := by
    rw [hD, ← mul_add, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsL.le
    linarith [le_abs_self B, le_abs_self J]
  exact abs_lt.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩

/-- A bounded composition against functions which converge in mean. -/
theorem tendsto_integral_mul_comp_mul {g f w : α → ℝ} {fn wn : ℕ → α → ℝ} {F : ℝ → ℝ}
    {Γ Φ : ℝ} (hΓ : 0 ≤ Γ) (hg : AEStronglyMeasurable g ν)
    (hgb : ∀ p, |g p| ≤ Γ) (hfn : ∀ n, AEStronglyMeasurable (fn n) ν)
    (hfn0 : ∀ n p, 0 ≤ fn n p) (hf0 : ∀ p, 0 ≤ f p)
    (hlim : ∀ᵐ p ∂ν, Tendsto (fun n => fn n p) atTop (𝓝 (f p)))
    (hw : Integrable w ν) (hwn : ∀ n, Integrable (wn n) ν)
    (hwlim : Tendsto (fun n => ∫ p, |wn n p - w p| ∂ν) atTop (𝓝 0))
    (hFc : ContinuousOn F (Ici 0)) (hF : ∀ v, 0 ≤ v → |F v| ≤ Φ) :
    Tendsto (fun n => ∫ p, g p * (F (fn n p) * wn n p) ∂ν) atTop
      (𝓝 (∫ p, g p * (F (f p) * w p) ∂ν)) := by
  have hFc' : Continuous fun v => F (max v 0) :=
    hFc.comp_continuous (continuous_id.max continuous_const) fun v => le_max_right v 0
  have hFm : ∀ n, AEStronglyMeasurable (fun p => F (fn n p)) ν := fun n =>
    (hFc'.comp_aestronglyMeasurable (hfn n)).congr (Eventually.of_forall fun p => by
      simp [max_eq_left (hfn0 n p)])
  have hmul : ∀ n {v : α → ℝ}, Integrable v ν → Integrable (fun p => g p * (F (fn n p) * v p)) ν :=
    fun n v hv => (hv.bdd_mul (c := Φ) (hFm n) (Eventually.of_forall fun p => by
      simpa using hF _ (hfn0 n p))).bdd_mul (c := Γ) hg
      (Eventually.of_forall fun p => by simpa using hgb p)
  have h1 : Tendsto (fun n => ∫ p, g p * (F (fn n p) * w p) ∂ν) atTop
      (𝓝 (∫ p, g p * (F (f p) * w p) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => Γ * (Φ * |w p|))
      (fun n => (hmul n hw).aestronglyMeasurable) ((hw.abs.const_mul _).const_mul _)
      (fun n => Eventually.of_forall fun p => ?_) ?_
    · rw [norm_eq_abs, abs_mul, abs_mul]
      gcongr
      · exact hgb p
      · exact hF _ (hfn0 n p)
    · filter_upwards [hlim] with p hp
      exact tendsto_const_nhds.mul (((hFc _ (hf0 p)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hp, Eventually.of_forall fun n => hfn0 n p⟩)).mul
          tendsto_const_nhds)
  have h2 : Tendsto (fun n => (∫ p, g p * (F (fn n p) * wn n p) ∂ν) -
      ∫ p, g p * (F (fn n p) * w p) ∂ν) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hwlim.const_mul (Γ * Φ))
    rw [norm_eq_abs, ← integral_sub (hmul n (hwn n)) (hmul n hw), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ((hmul n (hwn n)).sub
      (hmul n hw)).abs (((hwn n).sub hw).abs.const_mul _) fun p => ?_)
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, mul_assoc]
    gcongr
    · exact hgb p
    · exact hF _ (hfn0 n p)
  simpa using h2.add h1

end FarTopology.InstantonClosed
