/-
A smooth curve through a rapidly converging sequence of short segments.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The special curve lemma

If the displacements `d n` and the velocities `a n` tend to zero faster than every power of
`2⁻ⁿ`, one smooth curve is `s ↦ x + d n + s • a n` near the time `2⁻ⁿ` for every `n`, and is at
`x` at time zero.  This is the curve by which Boman's theorem detects unbounded derivatives.

## Main results

* `LowDimensionalTopology.Boman.exists_smooth_curve_through`
* `LowDimensionalTopology.Boman.summable_two_pow_mul_inv`: squares in the exponent are fast enough.
-/

noncomputable section

open Filter Function Set Topology
open scoped ContDiff

namespace LowDimensionalTopology.Boman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sequence bounded by a multiple of `2^(-n²)` stays summable against every exponential. -/
theorem summable_two_pow_mul_inv (k : ℕ) {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) {C : ℝ}
    (hb : ∀ n, b n ≤ C * ((2 : ℝ) ^ (n * n))⁻¹) :
    Summable fun n => (2 : ℝ) ^ (k * n) * b n := by
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n => |C| * ((1 / 2 : ℝ) ^ n)) (summable_geometric_two.mul_left _) ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hb0 n))]
  calc (2 : ℝ) ^ (k * n) * b n ≤ (2 : ℝ) ^ (k * n) * (|C| * ((2 : ℝ) ^ (n * n))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ((hb n).trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ = |C| * ((2 : ℝ) ^ (k * n) / (2 : ℝ) ^ (n * n)) := by ring
    _ ≤ |C| * ((1 / 2 : ℝ) ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
        rw [div_le_iff₀ (by positivity), div_pow, one_pow, div_mul_eq_mul_div, le_div_iff₀
          (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ one_le_two (by nlinarith)

/-- The bump that is one on `[-1/2, 1/2]` and zero outside `(-1, 1)`. -/
def unitBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The half-width of the window about the time `2⁻ⁿ`. -/
def window (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 3))⁻¹

/-- The windows have positive width. -/
theorem window_pos (n : ℕ) : 0 < window n := by
  unfold window
  positivity

/-- The times `2⁻ⁿ` are farther apart than the sum of the windows. -/
theorem window_add_window_le {m n : ℕ} (hmn : m ≠ n) :
    window m + window n ≤ |((2 : ℝ) ^ m)⁻¹ - ((2 : ℝ) ^ n)⁻¹| := by
  wlog h : m < n generalizing m n
  · rw [add_comm, abs_sub_comm]
    exact this hmn.symm (lt_of_le_of_ne (not_lt.1 h) hmn.symm)
  have hle : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ m)⁻¹ / 2 := by
    rw [show ((2 : ℝ) ^ m)⁻¹ / 2 = ((2 : ℝ) ^ (m + 1))⁻¹ by rw [pow_succ, mul_inv]; ring]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)
  have hpos : 0 < ((2 : ℝ) ^ m)⁻¹ := by positivity
  have hw : ∀ j, window j = ((2 : ℝ) ^ j)⁻¹ / 8 := fun j => by
    rw [window, pow_add, mul_inv]
    norm_num
    ring
  rw [abs_of_nonneg (by linarith), hw, hw]
  linarith

/-- The segment of the special curve in the window about the time `2⁻ⁿ`. -/
def segment (d a : ℕ → E) (n : ℕ) (t : ℝ) : E :=
  unitBump ((t - ((2 : ℝ) ^ n)⁻¹) / window n) • (d n + (t - ((2 : ℝ) ^ n)⁻¹) • a n)

/-- The segments are smooth. -/
theorem contDiff_segment (d a : ℕ → E) (n : ℕ) : ContDiff ℝ ∞ (segment d a n) :=
  (unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).smul
    (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const))

/-- A segment vanishes outside its window. -/
theorem segment_eq_zero (d a : ℕ → E) (n : ℕ) {t : ℝ}
    (ht : window n ≤ |t - ((2 : ℝ) ^ n)⁻¹|) : segment d a n t = 0 := by
  rw [segment, unitBump.zero_of_le_dist, zero_smul]
  show (1 : ℝ) ≤ _
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (window_pos n), le_div_iff₀ (window_pos n),
    one_mul]
  exact ht

/-- The derivatives of a segment are bounded by powers of `2ⁿ` times its data. -/
theorem exists_bound_segment (k : ℕ) :
    ∃ C : ℝ, ∀ (d a : ℕ → E) (n : ℕ) (t : ℝ),
      ‖iteratedFDeriv ℝ k (segment d a n) t‖ ≤ C * ((2 : ℝ) ^ (k * n) * (‖d n‖ + ‖a n‖)) := by
  set φ : ℝ → ℝ := fun u => unitBump u with hφ
  set ψ : ℝ → ℝ := fun u => unitBump u * u with hψ
  have hφd : ContDiff ℝ ∞ φ := unitBump.contDiff
  have hψd : ContDiff ℝ ∞ ψ := unitBump.contDiff.mul contDiff_id
  have hφc : HasCompactSupport φ := unitBump.hasCompactSupport
  have hψc : HasCompactSupport ψ := hφc.mul_right
  obtain ⟨A, hA⟩ := (hφc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hφd.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
  obtain ⟨B, hB⟩ := (hψc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hψd.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(2 : ℝ) ^ (3 * k) * (A + B), fun d a n t => ?_⟩
  set r := window n with hr
  set s := ((2 : ℝ) ^ n)⁻¹ with hs
  have hr0 : 0 < r := window_pos n
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hkinf : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hkey : ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ → ∀ v : E,
      iteratedDeriv k (fun u => θ ((u - s) / r) • v) t =
        ((r⁻¹) ^ k * iteratedDeriv k θ ((t - s) / r)) • v := fun θ hθ v => by
    have hc : ContDiff ℝ ∞ fun u => θ ((u - s) / r) :=
      hθ.comp ((contDiff_id.sub contDiff_const).div_const _)
    rw [iteratedDeriv_smul_const (hc.of_le hkinf).contDiffAt]
    congr 1
    have h1 : (fun u => θ ((u - s) / r)) = fun u => (fun z => θ (r⁻¹ * z)) (u - s) := by
      funext u
      rw [div_eq_inv_mul]
    rw [h1, congrFun (iteratedDeriv_comp_sub_const (f := fun z => θ (r⁻¹ * z)) (n := k) (s := s)) t,
      iteratedDeriv_comp_const_mul (hθ.of_le hkinf)]
    rw [div_eq_inv_mul]
  have hfun : segment d a n =
      (fun u => φ ((u - s) / r) • d n) + fun u => ψ ((u - s) / r) • (r • a n) := by
    funext u
    simp only [segment, hφ, hψ, Pi.add_apply, ← hs, ← hr, smul_add, smul_smul]
    congr 2
    field_simp
  have hsm : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ v : E,
      ContDiff ℝ ∞ fun u => θ ((u - s) / r) • v := fun θ hθ v =>
    (hθ.comp ((contDiff_id.sub contDiff_const).div_const _)).smul contDiff_const
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfun,
    iteratedDeriv_add ((hsm φ hφd (d n)).of_le hkinf).contDiffAt
      ((hsm ψ hψd (r • a n)).of_le hkinf).contDiffAt,
    hkey φ hφd, hkey ψ hψd]
  refine (norm_add_le _ _).trans ?_
  have hpow : (r⁻¹) ^ k = (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ (k * n) := by
    rw [hr, window, inv_inv, ← pow_mul, ← pow_add]
    congr 1
    ring
  have h1 : |iteratedDeriv k φ ((t - s) / r)| ≤ A := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hA _
  have h2 : |iteratedDeriv k ψ ((t - s) / r)| ≤ B := by
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hB _
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, norm_pow, abs_of_pos hr0,
    abs_two, hpow]
  calc _ ≤ 2 ^ (3 * k) * 2 ^ (k * n) * A * ‖d n‖ + 2 ^ (3 * k) * 2 ^ (k * n) * B * (1 * ‖a n‖) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ (2 : ℝ) ^ (3 * k) * 2 ^ (k * n) * (A * ‖a n‖ + B * ‖d n‖) := by positivity
        linarith

/-- **The special curve lemma.** -/
theorem exists_smooth_curve_through [CompleteSpace E] (x : E) {d a : ℕ → E}
    (hda : ∀ k : ℕ, Summable fun n => (2 : ℝ) ^ (k * n) * (‖d n‖ + ‖a n‖)) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ c 0 = x ∧
      ∀ n, ∀ᶠ s in 𝓝 (0 : ℝ), c (((2 : ℝ) ^ n)⁻¹ + s) = x + d n + s • a n := by
  choose C hC using fun k => exists_bound_segment (E := E) k
  refine ⟨fun t => x + ∑' n, segment d a n t, contDiff_const.add ?_, ?_, fun n => ?_⟩
  · exact contDiff_tsum (v := fun k n => C k * ((2 : ℝ) ^ (k * n) * (‖d n‖ + ‖a n‖)))
      (fun n => contDiff_segment d a n) (fun k _ => (hda k).mul_left _)
      fun k n t _ => hC k d a n t
  · have h : ∀ n, segment d a n 0 = 0 := fun n => segment_eq_zero d a n <| by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _))
    simp [h]
  · have hw : Metric.ball (0 : ℝ) (window n / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds _ (half_pos (window_pos n))
    filter_upwards [hw] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [tsum_eq_single n fun m hm => segment_eq_zero d a m ?_]
    · rw [segment, add_sub_cancel_left, unitBump.one_of_mem_closedBall, one_smul, add_assoc]
      show _ ∈ Metric.closedBall (0 : ℝ) (1 / 2)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (window_pos n),
        div_le_iff₀ (window_pos n)]
      linarith
    · have h1 := window_add_window_le hm.symm
      have h2 : |((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹| ≤
          |((2 : ℝ) ^ n)⁻¹ + s - ((2 : ℝ) ^ m)⁻¹| + |s| := by
        have := abs_sub (((2 : ℝ) ^ n)⁻¹ + s - ((2 : ℝ) ^ m)⁻¹) s
        simpa [show ((2 : ℝ) ^ n)⁻¹ + s - ((2 : ℝ) ^ m)⁻¹ - s =
          ((2 : ℝ) ^ n)⁻¹ - ((2 : ℝ) ^ m)⁻¹ by ring] using this
      have := window_pos n
      linarith

end LowDimensionalTopology.Boman

end
