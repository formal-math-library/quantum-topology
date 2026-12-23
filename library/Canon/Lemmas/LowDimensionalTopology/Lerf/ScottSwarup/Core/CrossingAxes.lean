/-
Crossing axes in a Fuchsian group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Core.CrossingCurves
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Hyperbolic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Crossing axes

Two hyperbolic matrices that do not commute generate, in a group whose elements other than `±1`
are all hyperbolic, two matrices whose axes cross.  A continuous curve that one of them shifts
along itself then meets every such curve of the other: in the coordinates of the first axis one
curve goes from bottom to top within a strip and the other from left to right.

## Main results

* `LowDimensionalTopology.Lerf.exists_forall_periodic_meet`
* `LowDimensionalTopology.Lerf.exists_invariant_axis_ratio`
-/

open Filter Topology Matrix Set
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- Real matrices of size two. -/
abbrev Mat₂ : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The entries of a product of two matrices of size two. -/
theorem mul_apply_two (A B : Mat₂) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The inverse of a matrix of determinant one. -/
theorem coe_inv_two (Q : SL(2, ℝ)) :
    ((Q⁻¹ : SL(2, ℝ)) : Mat₂) = !![Q 1 1, -Q 0 1; -Q 1 0, Q 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- Conjugates of commuting elements commute. -/
theorem conj_commute {G : Type*} [Group G] {g h : G} (hgh : g * h = h * g) (P : G) :
    P⁻¹ * g * P * (P⁻¹ * h * P) = P⁻¹ * h * P * (P⁻¹ * g * P) := by
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc g, hgh, mul_assoc]

/-- The slope against the imaginary axis, and the height along it. -/
def axisCoord (z : ℍ) : ℂ := ⟨z.re / z.im, Real.log (Complex.normSq z)⟩

theorem continuous_axisCoord : Continuous axisCoord := by
  have : axisCoord = fun z : ℍ =>
      ((z.re / z.im : ℝ) : ℂ) + (Real.log (Complex.normSq z) : ℝ) * Complex.I := by
    funext z; simp [axisCoord, Complex.ext_iff]
  rw [this]
  refine .add ?_ (.mul ?_ continuous_const) <;> refine Complex.continuous_ofReal.comp ?_
  · exact UpperHalfPlane.continuous_re.div₀ UpperHalfPlane.continuous_im fun z => z.im_pos.ne'
  · exact Real.continuousOn_log.comp_continuous
      (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
      fun z => (UpperHalfPlane.normSq_pos z).ne'

/-- The denominator of a matrix of determinant one at a point of the plane. -/
theorem normSq_denom_eq (Q : SL(2, ℝ)) (w : ℍ) :
    Complex.normSq ((Q 1 0 : ℂ) * w + Q 1 1) =
      Q 1 0 ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * (Q 1 0 * Q 1 1) * w.re + Q 1 1 ^ 2 := by
  simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

/-- The axis coordinates of a moved point. -/
theorem axisCoord_smul (Q : SL(2, ℝ)) (w : ℍ) :
    (axisCoord (Q • w)).re = (Q 0 0 * Q 1 0 * (w.re ^ 2 + w.im ^ 2)
        + (Q 0 0 * Q 1 1 + Q 0 1 * Q 1 0) * w.re + Q 0 1 * Q 1 1) / w.im ∧
      (axisCoord (Q • w)).im = Real.log
        ((Q 0 0 ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * (Q 0 0 * Q 0 1) * w.re + Q 0 1 ^ 2) /
          (Q 1 0 ^ 2 * (w.re ^ 2 + w.im ^ 2) + 2 * (Q 1 0 * Q 1 1) * w.re + Q 1 1 ^ 2)) := by
  have hc : ((Q • w : ℍ) : ℂ) = ((Q 0 0 : ℂ) * w + Q 0 1) / ((Q 1 0 : ℂ) * w + Q 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
  have hd : Complex.normSq ((Q 1 0 : ℂ) * w + Q 1 1) ≠ 0 := by
    refine fun h => ?_
    have h0 := Complex.normSq_eq_zero.1 h
    have him : Q 1 0 * w.im = 0 := by simpa using congrArg Complex.im h0
    rcases mul_eq_zero.1 him with hz | hz
    · have : Q 1 1 = 0 := by simpa [hz] using congrArg Complex.re h0
      simp [hz, this] at hdet
    · exact w.im_pos.ne' hz
  constructor
  · show (Q • w).re / (Q • w).im = _
    rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, hc, Complex.div_re, Complex.div_im]
    rw [← add_div, ← sub_div, div_div_div_cancel_right₀ hd]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_zero]
    congr 1
    · ring
    · linear_combination w.im * hdet
  · show Real.log (Complex.normSq ((Q • w : ℍ) : ℂ)) = _
    rw [hc, map_div₀, normSq_denom_eq]
    congr 2
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring

/-- A diagonal matrix moves along the axis. -/
theorem axisCoord_smul_of_diagonal (Q : SL(2, ℝ)) (h01 : Q 0 1 = 0) (h10 : Q 1 0 = 0) (w : ℍ) :
    (axisCoord (Q • w)).re = (axisCoord w).re ∧
      (axisCoord (Q • w)).im = (axisCoord w).im + 4 * Real.log |Q 0 0| := by
  have hdet : Q 0 0 * Q 1 1 = 1 := by
    have : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
    simpa [h01, h10] using this
  have hN : w.re ^ 2 + w.im ^ 2 = Complex.normSq w := by
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  obtain ⟨h1, h2⟩ := axisCoord_smul Q w
  refine ⟨?_, ?_⟩
  · rw [h1]; simp [h01, h10, hdet, axisCoord]
  · have ha : Q 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    rw [h2, show Q 1 1 = (Q 0 0)⁻¹ from eq_inv_of_mul_eq_one_right hdet, hN]
    simp only [h01, h10, axisCoord, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, add_zero, zero_add, inv_pow, div_inv_eq_mul]
    rw [Real.log_mul (mul_ne_zero (pow_ne_zero _ ha) (UpperHalfPlane.normSq_pos w).ne')
      (pow_ne_zero _ ha), Real.log_mul (pow_ne_zero _ ha) (UpperHalfPlane.normSq_pos w).ne',
      Real.log_pow, Real.log_abs]
    push_cast; ring

/-- A curve that a diagonal matrix shifts along itself runs within a strip from bottom to top. -/
theorem periodic_axisCoord {Q : SL(2, ℝ)} (h01 : Q 0 1 = 0) (h10 : Q 1 0 = 0) (ha : 1 < |Q 0 0|)
    {γ : ℝ → ℍ} (hγ : Continuous γ) (hper : ∀ t, γ (t + 1) = Q • γ t) :
    (∃ M, ∀ t, |(axisCoord (γ t)).re| ≤ M) ∧
      Tendsto (fun t => (axisCoord (γ t)).im) atTop atTop ∧
      Tendsto (fun t => (axisCoord (γ t)).im) atBot atBot := by
  set L := 4 * Real.log |Q 0 0|
  have hL : 0 < L := mul_pos (by norm_num) (Real.log_pos ha)
  have h1 : Function.Periodic (fun t => (axisCoord (γ t)).re) 1 := fun t => by
    simp only [hper, (axisCoord_smul_of_diagonal Q h01 h10 _).1]
  have hc := continuous_axisCoord.comp hγ
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (Complex.continuous_re.comp hc)).isBounded.exists_norm_le
  have h2 : ∀ (t : ℝ) (n : ℤ), (axisCoord (γ (t + n))).im = (axisCoord (γ t)).im + n * L := by
    intro t n
    induction n using Int.induction_on with
    | zero => simp
    | succ k hk =>
      push_cast at hk ⊢
      rw [← add_assoc, hper, (axisCoord_smul_of_diagonal Q h01 h10 _).2, hk]; ring
    | pred k hk =>
      push_cast at hk ⊢
      have h := (axisCoord_smul_of_diagonal Q h01 h10 (γ (t + (-(k : ℝ) - 1)))).2
      rw [← hper, show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, hk] at h
      linarith
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (Complex.continuous_im.comp hc) |>.isBounded.exists_norm_le
  have hb : ∀ t : ℝ, |(axisCoord (γ t)).im - t * L| ≤ N + L := fun t => by
    have h := h2 (t - ⌊t⌋) ⌊t⌋
    rw [sub_add_cancel] at h
    have h3 : ‖(axisCoord (γ (t - ⌊t⌋))).im‖ ≤ N := hN _ ⟨t - ⌊t⌋,
      ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, rfl⟩
    rw [Real.norm_eq_abs, abs_le] at h3
    rw [abs_le]
    constructor <;> nlinarith [Int.floor_le t, Int.lt_floor_add_one t]
  refine ⟨⟨M, fun t => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy, hyt⟩ := h1.exists_mem_Ico₀ one_pos t
    rw [show (axisCoord (γ t)).re = (axisCoord (γ y)).re from hyt, ← Real.norm_eq_abs]
    exact hM _ ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩
  · refine tendsto_atTop_mono (f := fun t => t * L + (-(N + L))) (fun t => ?_)
      (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hL))
    linarith [(abs_le.1 (hb t)).1]
  · refine tendsto_atBot_mono (f := fun t => t * L + (N + L)) (fun t => ?_)
      (tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_mul_const hL))
    linarith [(abs_le.1 (hb t)).2]

/-- Ratios of two squares of linear forms in a cone are bounded on both sides. -/
theorem exists_bound_log_ratio {a b c d B : ℝ} (hab : a * b ≠ 0) (hcd : c * d ≠ 0) :
    ∃ C, ∀ u v : ℝ, 0 < v → |u| ≤ B * v →
      |Real.log ((a ^ 2 * (u ^ 2 + v ^ 2) + 2 * (a * b) * u + b ^ 2) /
        (c ^ 2 * (u ^ 2 + v ^ 2) + 2 * (c * d) * u + d ^ 2))| ≤ C := by
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 hab
  obtain ⟨hc, hd⟩ := mul_ne_zero_iff.1 hcd
  set κ := 1 / (4 * (B ^ 2 + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have low : ∀ p q : ℝ, ∀ u v : ℝ, 0 < v → |u| ≤ B * v →
      κ * (p ^ 2 * (u ^ 2 + v ^ 2) + q ^ 2) ≤ p ^ 2 * (u ^ 2 + v ^ 2) + 2 * (p * q) * u + q ^ 2 ∧
      p ^ 2 * (u ^ 2 + v ^ 2) + 2 * (p * q) * u + q ^ 2 ≤
        2 * (p ^ 2 * (u ^ 2 + v ^ 2) + q ^ 2) := by
    intro p q u v hv hu
    have hu2 : u ^ 2 ≤ B ^ 2 * v ^ 2 := by
      nlinarith [abs_nonneg u, sq_abs u, mul_self_le_mul_self (abs_nonneg u) hu]
    refine ⟨?_, by nlinarith [sq_nonneg (p * u - q), sq_nonneg (p * v)]⟩
    rw [hκ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (B ^ 2 + 1) * (p * u + q) - (p * u - q)), sq_nonneg (p * v),
      sq_nonneg (p * u + q), mul_nonneg (sq_nonneg p) (sub_nonneg.2 hu2), sq_nonneg q,
      mul_nonneg (sq_nonneg B) (sq_nonneg (p * u + q))]
  set r := max (a ^ 2 / c ^ 2) (b ^ 2 / d ^ 2)
  set r' := min (a ^ 2 / c ^ 2) (b ^ 2 / d ^ 2)
  refine ⟨max |Real.log (κ / 2 * r')| |Real.log (2 / κ * r)|, fun u v hv hu => ?_⟩
  obtain ⟨h1, h2⟩ := low a b u v hv hu
  obtain ⟨h3, h4⟩ := low c d u v hv hu
  set N := u ^ 2 + v ^ 2
  have hN : 0 < N := by positivity
  set A := a ^ 2 * N + 2 * (a * b) * u + b ^ 2
  set D := c ^ 2 * N + 2 * (c * d) * u + d ^ 2
  have hA : 0 < A := lt_of_lt_of_le (by positivity) h1
  have hD : 0 < D := lt_of_lt_of_le (by positivity) h3
  have e1 : a ^ 2 * N + b ^ 2 ≤ r * (c ^ 2 * N + d ^ 2) := by
    have x1 : a ^ 2 ≤ r * c ^ 2 := (div_le_iff₀ (by positivity)).1 (le_max_left _ _)
    have x2 : b ^ 2 ≤ r * d ^ 2 := (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
    nlinarith
  have e2 : r' * (c ^ 2 * N + d ^ 2) ≤ a ^ 2 * N + b ^ 2 := by
    have x1 : r' * c ^ 2 ≤ a ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have x2 : r' * d ^ 2 ≤ b ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hr' : 0 < r' := lt_min (by positivity) (by positivity)
  have hr : 0 < r := hr'.trans_le (min_le_max)
  refine abs_le_max_abs_abs (Real.log_le_log (by positivity) ?_)
    (Real.log_le_log (div_pos hA hD) ?_)
  · rw [le_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left h4 (le_of_lt (mul_pos hκ0 hr'))]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hD hκ0]
    nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]

/-- A curve that runs along the imaginary axis is carried by `Q` to a curve across it, if the
two images of `∞` and `0` have opposite signs. -/
theorem crossing_axisCoord {Q : SL(2, ℝ)} (hQ : Q 0 0 * Q 0 1 * (Q 1 0 * Q 1 1) < 0) {B : ℝ} :
    (∃ C, ∀ w : ℍ, |(axisCoord w).re| ≤ B → |(axisCoord (Q • w)).im| ≤ C) ∧
      ∀ w : ℝ → ℍ, (∀ t, |(axisCoord (w t)).re| ≤ B) → ∀ F : Filter ℝ,
        (Tendsto (fun t => (axisCoord (w t)).im) F atTop →
          Tendsto (fun t => Q 0 0 * Q 1 0 * (axisCoord (Q • w t)).re) F atTop) ∧
        (Tendsto (fun t => (axisCoord (w t)).im) F atBot →
          Tendsto (fun t => Q 0 1 * Q 1 1 * (axisCoord (Q • w t)).re) F atTop) := by
  have hab : Q 0 0 * Q 0 1 ≠ 0 := left_ne_zero_of_mul hQ.ne
  have hcd : Q 1 0 * Q 1 1 ≠ 0 := right_ne_zero_of_mul hQ.ne
  have hbd : ∀ w : ℍ, |(axisCoord w).re| ≤ B → |w.re| ≤ B * w.im := fun w h => by
    simpa [axisCoord, abs_div, abs_of_pos w.im_pos, div_le_iff₀ w.im_pos] using h
  obtain ⟨C, hC⟩ := exists_bound_log_ratio (B := B) hab hcd
  refine ⟨⟨C, fun w hw => (axisCoord_smul Q w).2 ▸ hC _ _ w.im_pos (hbd w hw)⟩,
    fun w hw F => ?_⟩
  have hN : ∀ z : ℍ, (axisCoord z).im = Real.log (z.re ^ 2 + z.im ^ 2) := fun z => by
    show Real.log (Complex.normSq z) = _
    congr 1; simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
  have hv : ∀ t, (w t).re ^ 2 + (w t).im ^ 2 ≤ (B ^ 2 + 1) * (w t).im ^ 2 := fun t => by
    have h := hbd _ (hw t)
    nlinarith [abs_nonneg (w t).re, sq_abs (w t).re, mul_self_le_mul_self (abs_nonneg (w t).re) h]
  set K := Q 0 0 * Q 1 1 + Q 0 1 * Q 1 0
  set p := Q 0 0 * Q 1 0 with hp
  set q := Q 0 1 * Q 1 1 with hq
  have hpq : p * q < 0 := by rw [hp, hq]; linarith
  have low : ∀ x y : ℝ, x * y < 0 → ∀ t N : ℝ, N = (w t).re ^ 2 + (w t).im ^ 2 →
      (x ^ 2 * N - |x * K| * B * (w t).im + x * y) / (w t).im ≤
        x * ((x * N + K * (w t).re + y) / (w t).im) := fun x y _ t N _ => by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (w t).im_pos]
    have h := hbd _ (hw t)
    nlinarith [neg_abs_le (x * K * (w t).re), abs_mul (x * K) (w t).re, abs_nonneg (x * K),
      mul_le_mul_of_nonneg_left h (abs_nonneg (x * K))]
  constructor <;> intro ht
  · -- towards infinity
    have h2 : Tendsto (fun t => (w t).im) F atTop := by
      refine tendsto_atTop.2 fun R => ?_
      filter_upwards [ht.eventually_ge_atTop (Real.log ((B ^ 2 + 1) * (max R 1) ^ 2))] with t h
      rw [hN, Real.log_le_log_iff (by positivity) (by positivity)] at h
      by_contra hlt
      have h1 : (w t).im < max R 1 := lt_of_lt_of_le (not_le.1 hlt) (le_max_left _ _)
      nlinarith [hv t, (w t).im_pos, mul_self_lt_mul_self (w t).im_pos.le h1]
    have hp0 : 0 < p ^ 2 := by
      have : p ≠ 0 := left_ne_zero_of_mul hpq.ne
      positivity
    refine tendsto_atTop_mono' F ?_ (tendsto_atTop_add_const_right F (-|p * K| * B + p * q)
      (h2.const_mul_atTop hp0))
    filter_upwards [h2.eventually_ge_atTop 1] with t h1
    rw [(axisCoord_smul Q (w t)).1]
    refine le_trans ?_ (low p q hpq t _ rfl)
    rw [le_div_iff₀ (w t).im_pos]
    nlinarith [sq_nonneg (w t).re, mul_nonneg (le_of_lt (neg_pos.2 hpq)) (sub_nonneg.2 h1),
      mul_nonneg hp0.le (sq_nonneg (w t).re)]
  · -- towards zero
    have h2 : Tendsto (fun t => (w t).im) F (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun ε hε => ?_,
        .of_forall fun t => (w t).im_pos⟩
      filter_upwards [ht.eventually_lt_atBot (Real.log (ε ^ 2))] with t h
      rw [hN, Real.log_lt_log_iff (by positivity) (by positivity)] at h
      rw [Real.dist_eq, sub_zero, abs_of_pos (w t).im_pos]
      nlinarith [sq_nonneg (w t).re, (w t).im_pos]
    have hq0 : 0 < q ^ 2 := by
      have : q ≠ 0 := right_ne_zero_of_mul hpq.ne
      positivity
    refine tendsto_atTop_mono' F ?_ (tendsto_atTop_add_const_right F (-|q * K| * B - 1)
      ((tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hq0))
    have hsmall : ∀ᶠ t in F, -(p * q) * ((B ^ 2 + 1) * (w t).im) < 1 := by
      have : Tendsto (fun t => -(p * q) * ((B ^ 2 + 1) * (w t).im)) F (𝓝 0) := by
        simpa using ((tendsto_nhdsWithin_iff.1 h2).1.const_mul (B ^ 2 + 1)).const_mul (-(p * q))
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hsmall] with t hs
    rw [(axisCoord_smul Q (w t)).1]
    have h := hbd _ (hw t)
    rw [mul_div_assoc' q, le_div_iff₀ (w t).im_pos]
    simp only [Function.comp]
    have hinv : q ^ 2 * (w t).im⁻¹ * (w t).im = q ^ 2 := inv_mul_cancel_right₀ (w t).im_pos.ne' _
    nlinarith [neg_abs_le (q * K * (w t).re), abs_mul (q * K) (w t).re,
      mul_le_mul_of_nonneg_left h (abs_nonneg (q * K)), hinv,
      mul_le_mul_of_nonneg_left (hv t) (le_of_lt (neg_pos.2 hpq)),
      mul_lt_mul_of_pos_right hs (w t).im_pos]

/-- The inner product of the traceless parts of two matrices. -/
def tracePair (A B : Mat₂) : ℝ := (A * B).trace - A.trace * B.trace / 2

/-- The axes of `A` and `B` cross. -/
def AxesCross (A B : Mat₂) : Prop := tracePair A B ^ 2 < tracePair A A * tracePair B B

/-- Crossing does not depend on scaling. -/
theorem axesCross_smul_iff {A B : Mat₂} {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    AxesCross (x • A) (y • B) ↔ AxesCross A B := by
  have h : ∀ (A B : Mat₂) (x y : ℝ), tracePair (x • A) (y • B) = x * y * tracePair A B :=
    fun A B x y => by simp [tracePair, Matrix.trace_fin_two]; ring
  rw [AxesCross, h, h, h, AxesCross, mul_pow]
  rw [show x * x * tracePair A A * (y * y * tracePair B B) =
    (x * y) ^ 2 * (tracePair A A * tracePair B B) by ring]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- Crossing does not depend on the frame. -/
theorem axesCross_conj (P : SL(2, ℝ)) (A B : Mat₂) :
    AxesCross ((P : Mat₂) * A * (P⁻¹ : SL(2, ℝ))) ((P : Mat₂) * B * (P⁻¹ : SL(2, ℝ))) ↔
      AxesCross A B := by
  have h1 : ((P⁻¹ : SL(2, ℝ)) : Mat₂) * P = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have ht : ∀ A : Mat₂, ((P : Mat₂) * A * (P⁻¹ : SL(2, ℝ))).trace = A.trace := fun A => by
    rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
  have h : ∀ A B : Mat₂, tracePair ((P : Mat₂) * A * (P⁻¹ : SL(2, ℝ)))
      ((P : Mat₂) * B * (P⁻¹ : SL(2, ℝ))) = tracePair A B := fun A B => by
    rw [tracePair, ht, ht,
      show (P : Mat₂) * A * (P⁻¹ : SL(2, ℝ)) * ((P : Mat₂) * B * (P⁻¹ : SL(2, ℝ)))
      = (P : Mat₂) * (A * B) * (P⁻¹ : SL(2, ℝ)) by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((P⁻¹ : SL(2, ℝ)) : Mat₂) (P : Mat₂), h1, Matrix.one_mul],
      ht, tracePair]
  rw [AxesCross, h, h, h, AxesCross]

/-- Crossing of conjugates in the group. -/
theorem axesCross_coe_conj (P A B : SL(2, ℝ)) :
    AxesCross ((P * A * P⁻¹ : SL(2, ℝ)) : Mat₂) (P * B * P⁻¹ : SL(2, ℝ)) ↔
      AxesCross (A : Mat₂) B := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  exact axesCross_conj P A B

/-- Against a diagonal matrix crossing means a positive product of the off-diagonal entries. -/
theorem axesCross_diagonal_left {x y : ℝ} {B : Mat₂} (h : AxesCross !![x, 0; 0, y] B) :
    0 < B 0 1 * B 1 0 := by
  simp only [AxesCross, tracePair, Matrix.trace_fin_two, mul_apply_two] at h
  simp at h
  nlinarith [sq_nonneg (x - y), sq_nonneg (B 0 0 - B 1 1)]

/-- The off-diagonal entries of a conjugate of a diagonal matrix. -/
theorem offDiag_conj_diagonal (Q : SL(2, ℝ)) (x y : ℝ) :
    ((Q : Mat₂) * !![x, 0; 0, y] * (Q⁻¹ : SL(2, ℝ))) 0 1 *
        ((Q : Mat₂) * !![x, 0; 0, y] * (Q⁻¹ : SL(2, ℝ))) 1 0 =
      -(Q 0 0 * Q 0 1 * (Q 1 0 * Q 1 1)) * (x - y) ^ 2 := by
  simp only [coe_inv_two, mul_apply_two]
  simp
  ring

/-- **Powers with crossing axes.**  If `D = diag (a, a⁻¹)` and `Q diag (m, m⁻¹) Q⁻¹` have
`|a|, |m| > 1` and `Q₀₀ Q₁₁ < 0`, then for some `n` the axes of `Dⁿ Hⁿ⁻` and `D⁻ⁿ Hⁿ` cross. -/
theorem exists_axesCross_pow {a m : ℝ} (ha : 1 < |a|) (hm : 1 < |m|) (Q : SL(2, ℝ))
    (had : Q 0 0 * Q 1 1 < 0) :
    ∃ n : ℕ, AxesCross
      (!![a ^ n, 0; 0, (a ^ n)⁻¹] * ((Q : Mat₂) * !![(m ^ n)⁻¹, 0; 0, m ^ n] * (Q⁻¹ : SL(2, ℝ))))
      (!![(a ^ n)⁻¹, 0; 0, a ^ n] * ((Q : Mat₂) * !![m ^ n, 0; 0, (m ^ n)⁻¹] *
        (Q⁻¹ : SL(2, ℝ)))) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm; linarith
  have hlim : ∀ x : ℝ, 1 < |x| → Tendsto (fun n : ℕ => ((x ^ n) ^ 2)⁻¹) atTop (𝓝 0) := by
    intro x hx
    have h1 : |(x ^ 2)⁻¹| < 1 := by
      rw [abs_inv, abs_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hx two_ne_zero)
    refine (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h1).congr fun n => ?_
    rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  set F : ℝ × ℝ → Mat₂ × Mat₂ := fun p =>
    (!![1, 0; 0, p.1] * ((Q : Mat₂) * !![p.2, 0; 0, 1] * (Q⁻¹ : SL(2, ℝ))),
      !![p.1, 0; 0, 1] * ((Q : Mat₂) * !![1, 0; 0, p.2] * (Q⁻¹ : SL(2, ℝ)))) with hF
  have hcont : Continuous F := by
    have hd : ∀ f g : ℝ × ℝ → ℝ, Continuous f → Continuous g →
        Continuous fun p => (!![f p, 0; 0, g p] : Mat₂) := fun f g hf hg =>
      continuous_matrix fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hf, hg, continuous_const]
    refine .prodMk ?_ ?_ <;>
      exact ((hd _ _ (by fun_prop) (by fun_prop)).matrix_mul
        ((continuous_const.matrix_mul (hd _ _ (by fun_prop) (by fun_prop))).matrix_mul
          continuous_const))
  have hopen : IsOpen {p : Mat₂ × Mat₂ | AxesCross p.1 p.2} := by
    have : Continuous fun p : Mat₂ × Mat₂ => tracePair p.1 p.2 ^ 2 -
        tracePair p.1 p.1 * tracePair p.2 p.2 := by unfold tracePair; fun_prop
    simpa [AxesCross] using isOpen_lt this continuous_const (g := fun _ => (0 : ℝ))
  have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
  have h0 : AxesCross (F (0, 0)).1 (F (0, 0)).2 := by
    simp only [hF, AxesCross, tracePair, Matrix.trace_fin_two, coe_inv_two, mul_apply_two]
    simp
    have hbc : Q 0 1 * Q 1 0 ≠ 0 := fun h => by nlinarith
    nlinarith [mul_neg_of_neg_of_pos had (pow_two_pos_of_ne_zero hbc)]
  obtain ⟨n, hn⟩ := (((hlim a ha).prodMk_nhds (hlim m hm)).eventually
    ((hopen.preimage hcont).mem_nhds h0)).exists
  refine ⟨n, ?_⟩
  have key : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      (!![x, 0; 0, x⁻¹] * ((Q : Mat₂) * !![y⁻¹, 0; 0, y] * (Q⁻¹ : SL(2, ℝ)))) =
        (x * y) • (F ((x ^ 2)⁻¹, (y ^ 2)⁻¹)).1 ∧
      (!![x⁻¹, 0; 0, x] * ((Q : Mat₂) * !![y, 0; 0, y⁻¹] * (Q⁻¹ : SL(2, ℝ)))) =
        (x * y) • (F ((x ^ 2)⁻¹, (y ^ 2)⁻¹)).2 := fun x y hx hy => by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [hF, Matrix.smul_apply, smul_eq_mul, coe_inv_two, mul_apply_two] <;> simp <;>
      field_simp
  obtain ⟨h1, h2⟩ := key (a ^ n) (m ^ n) (pow_ne_zero _ ha0) (pow_ne_zero _ hm0)
  rw [h1, h2, axesCross_smul_iff] <;> first | exact hn | positivity

variable {B : Subgroup SL(2, ℝ)}

/-- A diagonal frame of a hyperbolic matrix. -/
theorem exists_diagonal_frame {M : SL(2, ℝ)} (h : 2 < |(M : Mat₂).trace|) :
    ∃ (P : SL(2, ℝ)) (l : ℝ), 1 < |l| ∧
      ((P⁻¹ * M * P : SL(2, ℝ)) : Mat₂) = !![l, 0; 0, l⁻¹] := by
  obtain ⟨P, l, hl, hD⟩ := GarsideBaxter.HigherTeichmuller.exists_frame_diagonal M h
  exact ⟨P, l, hl, by rw [hD, one_div]⟩

/-- Matrices of a group without parabolics that share an eigenline commute: in a frame where one
is diagonal, the other has both off-diagonal entries zero or neither. -/
theorem offDiag_eq_zero_of_mem
    (hB : ∀ M ∈ B, M = 1 ∨ M = -1 ∨ 2 < |(M : Mat₂).trace|) {g h P : SL(2, ℝ)} (hg : g ∈ B)
    (hh : h ∈ B) {l : ℝ} (hl : 1 < |l|) (hD : ((P⁻¹ * g * P : SL(2, ℝ)) : Mat₂) = !![l, 0; 0, l⁻¹])
    (h0 : (P⁻¹ * h * P : SL(2, ℝ)) 0 1 * (P⁻¹ * h * P : SL(2, ℝ)) 1 0 = 0) :
    (P⁻¹ * h * P : SL(2, ℝ)) 0 1 = 0 ∧ (P⁻¹ * h * P : SL(2, ℝ)) 1 0 = 0 := by
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl; linarith
  set A := P⁻¹ * g * P with hA
  set H := P⁻¹ * h * P with hH
  have hdet : H 0 0 * H 1 1 - H 0 1 * H 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact H.2
  rw [h0, sub_zero] at hdet
  have htr : ((g * h * g⁻¹ * h⁻¹ : SL(2, ℝ)) : Mat₂).trace = 2 := by
    have hc : g * h * g⁻¹ * h⁻¹ = P * (A * H * A⁻¹ * H⁻¹) * P⁻¹ := by
      rw [hA, hH]; group
    rw [hc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    simp only [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, coe_inv_two, mul_apply_two,
      hD]
    simp
    field_simp
    linear_combination (2 * l ^ 2) * hdet - (l ^ 4 + 1) * h0
  have hcomm : g * h = h * g := by
    rcases hB _ (B.mul_mem (B.mul_mem (B.mul_mem hg hh) (B.inv_mem hg)) (B.inv_mem hh)) with
      h1 | h1 | h1
    · rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    · rw [h1] at htr; simp at htr; norm_num at htr
    · rw [htr] at h1; norm_num at h1
  have hAH : (A : Mat₂) * H = H * A := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg Subtype.val (conj_commute hcomm P)
  have hne : l - l⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have : l * l = 1 := by nth_rw 2 [h]; exact mul_inv_cancel₀ hl0
    nlinarith [abs_mul_abs_self l]
  have e1 := congrFun (congrFun hAH 0) 1
  have e2 := congrFun (congrFun hAH 1) 0
  simp only [hD, mul_apply_two] at e1 e2
  simp at e1 e2
  exact ⟨(mul_eq_zero.1 (show (l - l⁻¹) * H 0 1 = 0 by linarith)).resolve_left hne,
    (mul_eq_zero.1 (show (l - l⁻¹) * H 1 0 = 0 by linarith)).resolve_left hne⟩

/-- **The axis of a commutative group.**  In the frame of a hyperbolic element, the matrices of
the group that commute with it keep the slope against the axis. -/
theorem exists_invariant_axis_ratio {g : SL(2, ℝ)} (hg : 2 < |(g : Mat₂).trace|) :
    ∃ P : SL(2, ℝ),
      (∀ h : SL(2, ℝ), g * h = h * g → ∀ z : ℍ,
        (axisCoord (P⁻¹ • h • z)).re = (axisCoord (P⁻¹ • z)).re) ∧
      ∃ L, 0 < L ∧ ∀ z : ℍ, (axisCoord (P⁻¹ • g • z)).im = (axisCoord (P⁻¹ • z)).im + L := by
  obtain ⟨P, l, hl, hD⟩ := exists_diagonal_frame hg
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl; linarith
  have key : ∀ h : SL(2, ℝ), ∀ z : ℍ, P⁻¹ • h • z = (P⁻¹ * h * P) • P⁻¹ • z := fun h z => by
    rw [mul_smul, mul_smul, smul_inv_smul]
  refine ⟨P, fun h hh z => ?_, 4 * Real.log |l|, mul_pos (by norm_num) (Real.log_pos hl),
    fun z => ?_⟩
  · have hAH : ((P⁻¹ * g * P : SL(2, ℝ)) : Mat₂) * (P⁻¹ * h * P : SL(2, ℝ)) =
        (P⁻¹ * h * P : SL(2, ℝ)) * (P⁻¹ * g * P : SL(2, ℝ)) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
      exact congrArg Subtype.val (conj_commute hh P)
    have hne : l - l⁻¹ ≠ 0 := by
      rw [sub_ne_zero]; intro h
      have : l * l = 1 := by nth_rw 2 [h]; exact mul_inv_cancel₀ hl0
      nlinarith [abs_mul_abs_self l]
    rw [hD] at hAH
    set H := P⁻¹ * h * P with hH
    have e1 := congrFun (congrFun hAH 0) 1
    have e2 := congrFun (congrFun hAH 1) 0
    simp only [mul_apply_two] at e1 e2
    simp at e1 e2
    rw [key, ← hH, (axisCoord_smul_of_diagonal H
      ((mul_eq_zero.1 (show (l - l⁻¹) * H 0 1 = 0 by linarith)).resolve_left hne)
      ((mul_eq_zero.1 (show (l - l⁻¹) * H 1 0 = 0 by linarith)).resolve_left hne) _).1]
  · rw [key, (axisCoord_smul_of_diagonal _ (by simp [hD]) (by simp [hD]) _).2]
    simp [hD]

/-- **Curves of crossing axes meet.**  If two matrices of a group without parabolics do not
commute, then there are two hyperbolic matrices of the group such that a continuous curve shifted
along itself by one meets every such curve of the other. -/
theorem exists_forall_periodic_meet
    (hB : ∀ M ∈ B, M = 1 ∨ M = -1 ∨ 2 < |(M : Mat₂).trace|) {g h : SL(2, ℝ)} (hg : g ∈ B)
    (hh : h ∈ B) (hne : g * h ≠ h * g) :
    ∃ M ∈ B, ∃ N ∈ B, ∀ γ η : ℝ → ℍ, Continuous γ → Continuous η →
      (∀ t, γ (t + 1) = M • γ t) → (∀ t, η (t + 1) = N • η t) → ∃ s t, γ s = η t := by
  -- two elements of the group with crossing axes
  have hgh : ∀ {x : SL(2, ℝ)}, x ∈ B → ∀ {y : SL(2, ℝ)}, x * y ≠ y * x →
      2 < |(x : Mat₂).trace| := fun {x} hx {y} hxy => by
    rcases hB x hx with rfl | rfl | h
    · simp at hxy
    · simp at hxy
    · exact h
  obtain ⟨P, a, ha, hD⟩ := exists_diagonal_frame (hgh hg hne)
  obtain ⟨R, m, hm, hE⟩ := exists_diagonal_frame (hgh hh (Ne.symm hne))
  set Q := P⁻¹ * R with hQ
  have hH : P⁻¹ * h * P = Q * (R⁻¹ * h * R) * Q⁻¹ := by rw [hQ]; group
  have hab : Q 0 0 * Q 0 1 * (Q 1 0 * Q 1 1) ≠ 0 := by
    intro h0
    have hz := offDiag_conj_diagonal Q m m⁻¹
    rw [h0, neg_zero, zero_mul, ← hE, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ← hH] at hz
    obtain ⟨z1, z2⟩ := offDiag_eq_zero_of_mem hB hg hh ha hD hz
    refine hne ?_
    have : (P⁻¹ * g * P) * (P⁻¹ * h * P) = (P⁻¹ * h * P) * (P⁻¹ * g * P) := by
      refine Subtype.ext ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.SpecialLinearGroup.coe_mul (P⁻¹ * g * P),
          Matrix.SpecialLinearGroup.coe_mul (P⁻¹ * h * P), mul_apply_two, hD] <;>
        simp [z1, z2, mul_comm]
    calc g * h = P * ((P⁻¹ * g * P) * (P⁻¹ * h * P)) * P⁻¹ := by group
      _ = P * ((P⁻¹ * h * P) * (P⁻¹ * g * P)) * P⁻¹ := by rw [this]
      _ = h * g := by group
  obtain ⟨M, hM, N, hN, hMN⟩ : ∃ M ∈ B, ∃ N ∈ B, AxesCross (M : Mat₂) N := by
    by_cases hneg : Q 0 0 * Q 0 1 * (Q 1 0 * Q 1 1) < 0
    · refine ⟨g, hg, h, hh, ?_⟩
      rw [show g = P * (P⁻¹ * g * P) * P⁻¹ by group, show h = P * (P⁻¹ * h * P) * P⁻¹ by group,
        axesCross_coe_conj, hH, Matrix.SpecialLinearGroup.coe_mul (Q * (R⁻¹ * h * R)),
        Matrix.SpecialLinearGroup.coe_mul Q, hD, hE]
      have hoff := offDiag_conj_diagonal Q m m⁻¹
      have hm0 : m ≠ 0 := fun h => by simp [h] at hm; linarith
      have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
      have hpos : ∀ x : ℝ, x ≠ 0 → 1 < |x| → 0 < (x - x⁻¹) ^ 2 := fun x hx h1 => by
        refine pow_two_pos_of_ne_zero (sub_ne_zero.2 fun h => ?_)
        have : x * x = 1 := by nth_rw 2 [h]; exact mul_inv_cancel₀ hx
        nlinarith [abs_mul_abs_self x]
      generalize (Q : Mat₂) * !![m, 0; 0, m⁻¹] * (Q⁻¹ : SL(2, ℝ)) = W at hoff ⊢
      have : 0 < W 0 1 * W 1 0 := by rw [hoff]; nlinarith [hpos m hm0 hm]
      simp only [AxesCross, tracePair, Matrix.trace_fin_two, mul_apply_two]
      simp
      nlinarith [mul_pos this (hpos a ha0 ha)]
    have hpos : 0 < Q 0 0 * Q 0 1 * (Q 1 0 * Q 1 1) :=
      lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hab)
    have hdet : Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact Q.2
    have hpow : ∀ (x : SL(2, ℝ)) (l : ℝ), (x : Mat₂) = !![l, 0; 0, l⁻¹] → ∀ n : ℕ,
        ((x ^ n : SL(2, ℝ)) : Mat₂) = !![l ^ n, 0; 0, (l ^ n)⁻¹] ∧
        (((x ^ n)⁻¹ : SL(2, ℝ)) : Mat₂) = !![(l ^ n)⁻¹, 0; 0, l ^ n] := fun x l hx n => by
      have h1 : ((x ^ n : SL(2, ℝ)) : Mat₂) = !![l ^ n, 0; 0, (l ^ n)⁻¹] := by
        induction n with
        | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
        | succ k ih =>
          rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hx]
          ext i j; fin_cases i <;> fin_cases j <;> simp only [mul_apply_two] <;>
            simp [pow_succ, mul_comm]
      exact ⟨h1, by rw [coe_inv_two, h1]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    -- `n` and `n'` with the sign which the crossing needs
    suffices ∀ (h' : SL(2, ℝ)) (R' : SL(2, ℝ)) (m' : ℝ), h' ∈ B → 1 < |m'| →
        ((R'⁻¹ * h' * R' : SL(2, ℝ)) : Mat₂) = !![m', 0; 0, m'⁻¹] →
        (P⁻¹ * R') 0 0 * (P⁻¹ * R') 1 1 < 0 → ∃ M ∈ B, ∃ N ∈ B, AxesCross (M : Mat₂) N by
      by_cases had : Q 0 0 * Q 1 1 < 0
      · exact this h R m hh hm hE had
      · obtain ⟨W, hW⟩ : ∃ W : SL(2, ℝ), (W : Mat₂) = !![0, -1; 1, 0] :=
          ⟨⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩, rfl⟩
        refine this h⁻¹ (R * W) m (B.inv_mem hh) hm ?_ ?_
        · have : (R * W)⁻¹ * h⁻¹ * (R * W) = W⁻¹ * (R⁻¹ * h * R)⁻¹ * W := by group
          rw [this, Matrix.SpecialLinearGroup.coe_mul (W⁻¹ * _),
            Matrix.SpecialLinearGroup.coe_mul W⁻¹, coe_inv_two, coe_inv_two, hE]
          ext i j; fin_cases i <;> fin_cases j <;> simp only [mul_apply_two, hW] <;> simp
        · rw [← mul_assoc, ← hQ]
          simp only [Matrix.SpecialLinearGroup.coe_mul, mul_apply_two, hW]
          simp
          nlinarith
    intro h' R' m' hh' hm' hE' had
    obtain ⟨n, hn⟩ := exists_axesCross_pow ha hm' (P⁻¹ * R') had
    obtain ⟨g1, g2⟩ := hpow _ a hD n
    obtain ⟨k1, k2⟩ := hpow _ m' hE' n
    refine ⟨g ^ n * (h' ^ n)⁻¹, B.mul_mem (B.pow_mem hg n) (B.inv_mem (B.pow_mem hh' n)),
      (g ^ n)⁻¹ * h' ^ n, B.mul_mem (B.inv_mem (B.pow_mem hg n)) (B.pow_mem hh' n), ?_⟩
    have hc : ∀ (X x : SL(2, ℝ)) (j : ℕ), (X⁻¹ * x * X) ^ j = X⁻¹ * x ^ j * X := fun X x j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih, pow_succ]; group
    have e1 : g ^ n * (h' ^ n)⁻¹ = P * ((P⁻¹ * g * P) ^ n *
        ((P⁻¹ * R') * ((R'⁻¹ * h' * R') ^ n)⁻¹ * (P⁻¹ * R')⁻¹)) * P⁻¹ := by
      rw [hc, hc]; group
    have e2 : (g ^ n)⁻¹ * h' ^ n = P * (((P⁻¹ * g * P) ^ n)⁻¹ *
        ((P⁻¹ * R') * (R'⁻¹ * h' * R') ^ n * (P⁻¹ * R')⁻¹)) * P⁻¹ := by
      rw [hc, hc]; group
    rw [e1, e2, axesCross_coe_conj]
    generalize P⁻¹ * R' = Z at hn ⊢
    generalize hA : (P⁻¹ * g * P) ^ n = A, hK : (R'⁻¹ * h' * R') ^ n = K at g1 g2 k1 k2 ⊢
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [g1, g2, k1, k2]
    exact hn
  -- the crossing curves
  have hyp : ∀ X : SL(2, ℝ), X ∈ B → ∀ Y : SL(2, ℝ),
      (AxesCross (X : Mat₂) Y ∨ AxesCross (Y : Mat₂) X) → 2 < |(X : Mat₂).trace| := by
    intro X hX Y hXY
    rcases hB X hX with rfl | rfl | h
    · simp only [AxesCross, tracePair, Matrix.trace_fin_two, mul_apply_two] at hXY
      simp at hXY
      rcases hXY with h | h <;> nlinarith
    · simp only [AxesCross, tracePair, Matrix.trace_fin_two, mul_apply_two] at hXY
      simp at hXY
      rcases hXY with h | h <;> nlinarith
    · exact h
  obtain ⟨S, l, hl, hS⟩ := exists_diagonal_frame (hyp M hM N (.inl hMN))
  obtain ⟨T, k, hk, hT⟩ := exists_diagonal_frame (hyp N hN M (.inr hMN))
  set U := S⁻¹ * T with hU
  have hUneg : U 0 0 * U 0 1 * (U 1 0 * U 1 1) < 0 := by
    have h := hMN
    rw [show M = S * (S⁻¹ * M * S) * S⁻¹ by group,
      show N = S * (U * (T⁻¹ * N * T) * U⁻¹) * S⁻¹ by rw [hU]; group] at h
    rw [axesCross_coe_conj, hS] at h
    have h' := axesCross_diagonal_left h
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT,
      offDiag_conj_diagonal] at h'
    nlinarith [sq_nonneg (k - k⁻¹)]
  refine ⟨M, hM, N, hN, fun γ η hγ hη hγM hηN => ?_⟩
  have hsmul : ∀ Z : SL(2, ℝ), Continuous fun z : ℍ => Z • z := fun Z =>
    (isometry_smul ℍ Z).continuous
  obtain ⟨⟨B₁, hB₁⟩, hγt, hγb⟩ := periodic_axisCoord (Q := S⁻¹ * M * S) (γ := fun t => S⁻¹ • γ t)
    (by simp [hS]) (by simp [hS]) (by simp [hS, hl]) ((hsmul _).comp hγ)
    fun t => by simp [hγM, mul_smul, smul_inv_smul]
  obtain ⟨⟨B₂, hB₂⟩, hηt, hηb⟩ := periodic_axisCoord (Q := T⁻¹ * N * T) (γ := fun t => T⁻¹ • η t)
    (by simp [hT]) (by simp [hT]) (by simp [hT, hk]) ((hsmul _).comp hη)
    fun t => by simp [hηN, mul_smul, smul_inv_smul]
  obtain ⟨⟨C, hC⟩, hends⟩ := crossing_axisCoord hUneg (B := B₂)
  have hUz : ∀ t, U • T⁻¹ • η t = S⁻¹ • η t := fun t => by rw [hU, mul_smul, smul_inv_smul]
  have htop := (hends _ hB₂ atTop).1 hηt
  have hbot := (hends _ hB₂ atBot).2 hηb
  simp only [hUz] at htop hbot
  set p := U 0 0 * U 1 0 with hp
  set q := U 0 1 * U 1 1 with hq
  have hpq : p * q < 0 := by rw [hp, hq]; linarith
  have hback : ∀ r : ℝ, r ≠ 0 → ∀ (f : ℝ → ℝ) (F : Filter ℝ),
      Tendsto (fun t => r * f t) F atTop →
      (0 < r → Tendsto f F atTop) ∧ (r < 0 → Tendsto f F atBot) := fun r hr f F h =>
    ⟨fun h0 => (tendsto_const_mul_atTop_of_pos h0).1 h,
      fun h0 => (tendsto_const_mul_atTop_of_neg h0).1 h⟩
  have hp0 : p ≠ 0 := left_ne_zero_of_mul hpq.ne
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hpq.ne
  have hinj : ∀ z w : ℍ, axisCoord z = axisCoord w → z = w := fun z w h => by
    have h1 := congrArg Complex.re h
    have h2 := Real.log_injOn_pos (UpperHalfPlane.normSq_pos z) (UpperHalfPlane.normSq_pos w)
      (congrArg Complex.im h)
    simp [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h2
    have h3 : z.re = (w.re / w.im) * z.im := by
      have : z.re / z.im = w.re / w.im := h1
      rw [← this, div_mul_cancel₀ _ z.im_pos.ne']
    have h4 : z.im = w.im := by
      have h5 : (z.im ^ 2 - w.im ^ 2) * ((w.re / w.im) ^ 2 + 1) = 0 := by
        rw [h3] at h2
        have : w.re = (w.re / w.im) * w.im := (div_mul_cancel₀ _ w.im_pos.ne').symm
        nth_rw 3 4 [this] at h2
        linear_combination h2
      have := (mul_eq_zero.1 h5).resolve_right (by positivity)
      nlinarith [z.im_pos, w.im_pos]
    exact UpperHalfPlane.ext (Complex.ext
      (by simp only [UpperHalfPlane.coe_re]; rw [h3, h4, div_mul_cancel₀ _ w.im_pos.ne'])
      (by simpa using h4))
  have hc₁ : Continuous fun t => axisCoord (S⁻¹ • γ t) :=
    continuous_axisCoord.comp ((hsmul _).comp hγ)
  have hc₂ : Continuous fun t => axisCoord (S⁻¹ • η t) :=
    continuous_axisCoord.comp ((hsmul _).comp hη)
  have hb₁ : ∀ s, |(axisCoord (S⁻¹ • γ s)).re| ≤ max B₁ C := fun s =>
    (hB₁ s).trans (le_max_left _ _)
  have hb₂ : ∀ t, |(axisCoord (S⁻¹ • η t)).im| ≤ max B₁ C := fun t =>
    (hUz t ▸ hC _ (hB₂ t)).trans (le_max_right _ _)
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · obtain ⟨s, t, hst⟩ := exists_eq_of_crossing hc₁ (hc₂.comp continuous_neg) hb₁
      (fun t => hb₂ (-t)) hγt hγb
      (((hback q hq0 _ _ hbot).1 (by nlinarith)).comp tendsto_neg_atTop_atBot)
      (((hback p hp0 _ _ htop).2 hneg).comp tendsto_neg_atBot_atTop)
    exact ⟨s, -t, smul_left_cancel _ (hinj _ _ hst)⟩
  · obtain ⟨s, t, hst⟩ := exists_eq_of_crossing hc₁ hc₂ hb₁ hb₂ hγt hγb
      ((hback p hp0 _ _ htop).1 hpos) ((hback q hq0 _ _ hbot).2 (by nlinarith))
    exact ⟨s, t, smul_left_cancel _ (hinj _ _ hst)⟩

end LowDimensionalTopology.Lerf
