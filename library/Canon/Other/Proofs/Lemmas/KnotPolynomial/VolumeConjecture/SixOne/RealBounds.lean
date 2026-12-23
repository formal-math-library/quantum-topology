import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Bounds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.LobachevskyBounds

/-!
# The potential of `6₁` on real arguments

With `x = n / N` and `w = k / N - x / 2` the real potential
`(-3 Λ (π x) + Λ (π (x / 2 + w)) + Λ (π (x / 2 - w))) / π` falls as `|w|` grows and lies below
each of its tangent lines in `x` on `1/2 ≤ x ≤ 1`, which gives its numerical bounds.

## Main results

* `Canon.SixOne.realValue_le_of_abs_le`
* `Canon.SixOne.realValue_le_tangent`
* `Canon.SixOne.realValue_edge_le`, `Canon.SixOne.realValue_le_max`
-/

noncomputable section

open Set

namespace Canon.SixOne

open FiveTwo (lobachevsky_le_pi_div_six)

/-- The real part of the potential at `(x, x / 2 + w)`. -/
def realValue (x w : ℝ) : ℝ :=
  (-3 * lobachevsky (Real.pi * x) + lobachevsky (Real.pi * (x / 2 + w)) +
    lobachevsky (Real.pi * (x / 2 - w))) / Real.pi

/-- The rate of change of `realValue` in `x`. -/
def realSlope (x w : ℝ) : ℝ :=
  3 * Real.log (2 * Real.sin (Real.pi * x)) -
    Real.log (2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * x))) / 2

/-- The real potential is even in `w`. -/
theorem realValue_neg (x w : ℝ) : realValue x (-w) = realValue x w := by
  rw [realValue, realValue, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- `sin (π a) > 0` inside the unit interval. -/
theorem sin_pi_mul_pos {a : ℝ} (h : 0 < a) (h' : a < 1) : 0 < Real.sin (Real.pi * a) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h) (by nlinarith [Real.pi_pos])

/-- The derivative of `Λ (π u)`. -/
theorem hasDerivAt_lobachevsky_pi_mul {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t)
    (h : 0 < u t) (h' : u t < 1) :
    HasDerivAt (fun t => lobachevsky (Real.pi * u t))
      (-Real.log (2 * Real.sin (Real.pi * u t)) * (Real.pi * u')) t := by
  have hs := sin_pi_mul_pos h h'
  refine ((hasDerivAt_lobachevsky_of_sin_ne_zero hs.ne').comp t
    (hu.const_mul Real.pi)).congr_deriv ?_
  rw [abs_of_pos (by positivity)]

/-- The real potential is continuous. -/
theorem continuous_realValue : Continuous fun p : ℝ × ℝ => realValue p.1 p.2 := by
  have := continuous_lobachevsky
  unfold realValue
  fun_prop

/-- The real potential falls as `|w|` grows. -/
theorem realValue_le_of_abs_le {x w v : ℝ} (hx : x ≤ 1) (hvw : |v| ≤ |w|) (hw : |w| ≤ x / 2) :
    realValue x w ≤ realValue x v := by
  have habs : ∀ u, realValue x |u| = realValue x u := fun u => by
    rcases abs_choice u with h | h <;> simp [h, realValue_neg]
  rw [← habs w, ← habs v]
  have hanti : AntitoneOn (realValue x) (Icc 0 (x / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_realValue.comp (by fun_prop : Continuous fun w => (x, w))).continuousOn
      (f' := fun u => -Real.log (2 * Real.sin (Real.pi * (x / 2 + u))) +
        Real.log (2 * Real.sin (Real.pi * (x / 2 - u))))
      (fun u hu => ?_) fun u hu => ?_ <;> rw [interior_Icc] at hu
    · have h1 := hasDerivAt_lobachevsky_pi_mul ((hasDerivAt_id u).const_add (x / 2))
        (by simp; linarith [hu.1, hu.2]) (by simp; linarith [hu.2])
      have h2 := hasDerivAt_lobachevsky_pi_mul ((hasDerivAt_id u).const_sub (x / 2))
        (by simp; linarith [hu.2]) (by simp; linarith [hu.1])
      refine (((h1.const_add (-3 * lobachevsky (Real.pi * x))).add h2).div_const
        Real.pi).congr_deriv ?_ |>.hasDerivWithinAt
      have := Real.pi_ne_zero
      simp only [id_eq]
      field_simp
    · have hs : Real.sin (Real.pi * (x / 2 - u)) ≤ Real.sin (Real.pi * (x / 2 + u)) := by
        have e : Real.sin (Real.pi * (x / 2 + u)) - Real.sin (Real.pi * (x / 2 - u)) =
            2 * Real.cos (Real.pi * (x / 2)) * Real.sin (Real.pi * u) := by
          rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
          ring
        have hc : 0 ≤ Real.cos (Real.pi * (x / 2)) := Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos, hu.1, hu.2], by nlinarith [Real.pi_pos]⟩
        have := sin_pi_mul_pos hu.1 (by linarith [hu.2])
        nlinarith
      have := Real.log_le_log (mul_pos two_pos (sin_pi_mul_pos (by linarith [hu.2])
        (by linarith [hu.1]))) (mul_le_mul_of_nonneg_left hs zero_le_two)
      linarith
  exact hanti ⟨abs_nonneg v, hvw.trans hw⟩ ⟨abs_nonneg w, hw⟩ hvw

/-- At fixed `|w| < 1/2` the real potential lies below its tangents in `x`. -/
theorem realValue_le_tangent {x x₀ w : ℝ} (hw : 0 ≤ w) (hx : 1 / 2 ≤ x) (hxw : 2 * w ≤ x)
    (hx' : x ≤ 1) (h0 : 1 / 2 ≤ x₀) (h0w : 2 * w < x₀) (h0' : x₀ < 1) :
    realValue x w ≤ realValue x₀ w + realSlope x₀ w * (x - x₀) := by
  have hd : ∀ t, 1 / 2 ≤ t → 2 * w < t → t < 1 →
      HasDerivAt (fun t => realValue t w) (realSlope t w) t := by
    intro t ht htw ht'
    have h1 := hasDerivAt_lobachevsky_pi_mul (hasDerivAt_id t) (by simp; linarith) (by simpa)
    have h2 := hasDerivAt_lobachevsky_pi_mul (((hasDerivAt_id t).div_const 2).add_const w)
      (by simp; linarith) (by simp; linarith)
    have h3 := hasDerivAt_lobachevsky_pi_mul (((hasDerivAt_id t).div_const 2).sub_const w)
      (by simp; linarith) (by simp; linarith)
    refine ((((h1.const_mul (-3)).add h2).add h3).div_const Real.pi).congr_deriv ?_
    have hy := sin_pi_mul_pos (show 0 < t / 2 + w by linarith) (show t / 2 + w < 1 by linarith)
    have hz := sin_pi_mul_pos (show 0 < t / 2 - w by linarith) (show t / 2 - w < 1 by linarith)
    have hprod : 2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * t)) =
        (2 * Real.sin (Real.pi * (t / 2 + w))) * (2 * Real.sin (Real.pi * (t / 2 - w))) := by
      rw [Real.cos_sub_cos, show (2 * Real.pi * w + Real.pi * t) / 2 = Real.pi * (t / 2 + w) by
          ring,
        show (2 * Real.pi * w - Real.pi * t) / 2 = -(Real.pi * (t / 2 - w)) by ring, Real.sin_neg]
      ring
    rw [realSlope, hprod, Real.log_mul (mul_pos two_pos hy).ne' (mul_pos two_pos hz).ne']
    have := Real.pi_ne_zero
    simp only [id_eq]
    field_simp
    ring
  have hmono : ∀ s t, 1 / 2 ≤ s → 2 * w < s → s ≤ t → t < 1 → realSlope t w ≤ realSlope s w := by
    intro s t hs hsw hst ht
    have h1 : Real.sin (Real.pi * t) ≤ Real.sin (Real.pi * s) := by
      rw [← Real.sin_pi_sub (Real.pi * t), ← Real.sin_pi_sub (Real.pi * s)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h2 : Real.cos (Real.pi * t) ≤ Real.cos (Real.pi * s) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hst Real.pi_pos.le)
    have h3 : Real.cos (Real.pi * s) < Real.cos (2 * Real.pi * w) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    have h4 := Real.log_le_log (mul_pos two_pos (sin_pi_mul_pos (show 0 < t by linarith) ht))
      (mul_le_mul_of_nonneg_left h1 zero_le_two)
    have h5 := Real.log_le_log (by linarith)
      (show 2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * s)) ≤
        2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * t)) by linarith)
    rw [realSlope, realSlope]
    linarith
  set φ := fun t => realValue t w - realSlope x₀ w * (t - x₀)
  have hc : Continuous φ :=
    (continuous_realValue.comp (by fun_prop : Continuous fun t => (t, w))).sub (by fun_prop)
  have hφ : ∀ t, 1 / 2 ≤ t → 2 * w < t → t < 1 →
      HasDerivAt φ (realSlope t w - realSlope x₀ w) t := fun t a b c => by
    simpa [φ] using (hd t a b c).fun_sub (((hasDerivAt_id t).sub_const x₀).const_mul _)
  suffices φ x ≤ φ x₀ by simp [φ] at this; linarith
  rcases le_total x₀ x with h | h
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ 1) hc.continuousOn
      (f' := fun t => realSlope t w - realSlope x₀ w) (fun t ht => ?_) (fun t ht => ?_)
      (left_mem_Icc.2 h0'.le) ⟨h, hx'⟩ h <;> rw [interior_Icc] at ht
    · exact (hφ t (by linarith [ht.1]) (by linarith [ht.1]) ht.2).hasDerivWithinAt
    · exact sub_nonpos.2 (hmono x₀ t h0 h0w ht.1.le ht.2)
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (max (1 / 2) (2 * w)) x₀)
      hc.continuousOn (f' := fun t => realSlope t w - realSlope x₀ w) (fun t ht => ?_)
      (fun t ht => ?_) ⟨max_le hx hxw, h⟩ (right_mem_Icc.2 (max_le h0 h0w.le)) h <;>
        rw [interior_Icc] at ht <;> obtain ⟨a, b⟩ := max_lt_iff.1 ht.1
    · exact (hφ t a.le b (by linarith [ht.2])).hasDerivWithinAt
    · exact sub_nonneg.2 (hmono t x₀ a.le b ht.2.le h0')

/-- Upper bounds of Lobachevsky's function at the multiples of `π` that are used. -/
theorem lobachevsky_upper_values :
    lobachevsky (Real.pi * (1 / 6)) ≤ 203 / 400 ∧
    lobachevsky (Real.pi * (53 / 250)) ≤ 4917 / 10000 ∧
    lobachevsky (Real.pi * (197 / 500)) ≤ 1127 / 5000 ∧
    lobachevsky (Real.pi * (46 / 125)) ≤ 2759 / 10000 ∧
    lobachevsky (Real.pi * (79 / 250)) ≤ 3677 / 10000 ∧
    lobachevsky (Real.pi * (93 / 1000)) ≤ 2253 / 5000 ∧
    lobachevsky (Real.pi * (907 / 2000)) ≤ 51 / 500 ∧
    lobachevsky (Real.pi * (33 / 100)) ≤ 861 / 2500 ∧
    lobachevsky (Real.pi * (67 / 200)) ≤ 1679 / 5000 ∧
    lobachevsky (Real.pi * (3 / 25)) ≤ 973 / 2000 ∧
    lobachevsky (Real.pi * (11 / 25)) ≤ 1307 / 10000 ∧
    lobachevsky (Real.pi * (8 / 75)) ≤ 2357 / 5000 ∧
    lobachevsky (Real.pi * (59 / 250)) ≤ 1181 / 2500 ∧
    lobachevsky (Real.pi * (117 / 1000)) ≤ 967 / 2000 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (lobachevsky_pi_mul_le (a := 52359 / 100000) (b := 1309 / 2500) (r := -32353 / 50000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 66601 / 100000) (b := 33301 / 50000) (r := -40647 / 100000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 61889 / 50000) (b := 123779 / 100000) (r := 2133 / 10000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 11561 / 10000) (b := 115611 / 100000) (r := 1813 / 12500)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 49637 / 50000) (b := 3971 / 4000) (r := -73 / 10000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 913 / 3125) (b := 29217 / 100000) (r := -123047 / 100000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum_two (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 142471 / 100000) (b := 17809 / 12500) (r := 7079 / 20000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 12959 / 12500) (b := 103673 / 100000) (r := 901 / 25000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 105243 / 100000) (b := 26311 / 25000) (r := 1277 / 25000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 37699 / 100000) (b := 377 / 1000) (r := -19511 / 20000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum_two (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 13823 / 10000) (b := 138231 / 100000) (r := 32373 / 100000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 3351 / 10000) (b := 33511 / 100000) (r := -54667 / 50000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum_two (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 74141 / 100000) (b := 37071 / 50000) (r := -14961 / 50000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)
  · refine (lobachevsky_pi_mul_le (a := 9189 / 25000) (b := 36757 / 100000) (r := -100089 / 100000)
      (by norm_num) (by linarith) (by linarith) (by norm_num)
      (le_log_of_expSum_two (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))).trans
      (by norm_num)

/-- Lower bounds of Lobachevsky's function at the multiples of `π` that are used. -/
theorem lobachevsky_lower_values :
    2537 / 5000 ≤ lobachevsky (Real.pi * (1 / 6)) ∧
    2147 / 5000 ≤ lobachevsky (Real.pi * (41 / 150)) ∧
    3013 / 10000 ≤ lobachevsky (Real.pi * (353 / 1000)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (by norm_num) (le_lobachevsky_pi_mul (a := 52359 / 100000) (b := 1309 / 2500)
      (r := -64701 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (log_le_of_expSum (by norm_num) (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))
      (by norm_num))
  · refine le_trans (by norm_num) (le_lobachevsky_pi_mul (a := 8587 / 10000) (b := 85871 / 100000)
      (r := -15231 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (log_le_of_expSum (by norm_num) (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))
      (by norm_num))
  · refine le_trans (by norm_num) (le_lobachevsky_pi_mul (a := 55449 / 50000) (b := 110899 / 100000)
      (r := 10347 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (log_le_of_expSum (by norm_num) (by norm_num [abs_le]) (by norm_num [expSum, abs_le]))
      (by norm_num))

/-- Lobachevsky's function is at most `0.5075` on `[0, π]`. -/
theorem lobachevsky_le_max {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    lobachevsky (Real.pi * a) ≤ 203 / 400 := by
  refine (lobachevsky_le_pi_div_six ha ha').trans ?_
  rw [show Real.pi / 6 = Real.pi * (1 / 6) by ring]
  exact lobachevsky_upper_values.1

/-- `Λ (π a) = -Λ (π (1 - a))`. -/
theorem lobachevsky_pi_mul_one_sub (a : ℝ) :
    lobachevsky (Real.pi * a) = -lobachevsky (Real.pi * (1 - a)) := by
  rw [mul_one_sub, lobachevsky_pi_sub, neg_neg]

/-- The logarithmic form of the slope is non-negative when the powers compare. -/
theorem realSlope_nonneg_of_le {x w : ℝ}
    (hD : 0 < Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * x))
    (h : 2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * x)) ≤
      (2 * Real.sin (Real.pi * x)) ^ 6) : 0 ≤ realSlope x w := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at this
  push_cast at this
  rw [realSlope]
  linarith

/-- The logarithmic form of the slope is non-positive when the powers compare. -/
theorem realSlope_nonpos_of_le {x w : ℝ} (hx : 0 < x) (hx' : x < 1)
    (h : (2 * Real.sin (Real.pi * x)) ^ 6 ≤
      2 * (Real.cos (2 * Real.pi * w) - Real.cos (Real.pi * x))) : realSlope x w ≤ 0 := by
  have := sin_pi_mul_pos hx hx'
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at this
  push_cast at this
  rw [realSlope]
  linarith

/-- Polynomial bounds of sine and cosine of `π q`. -/
theorem sin_cos_pi_mul_mem {q a b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ Real.pi * q) (h2 : Real.pi * q ≤ b)
    (hb : b ≤ 3 / 2) :
    (a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ Real.sin (Real.pi * q) ∧
      Real.sin (Real.pi * q) ≤ b - b ^ 3 / 6 + b ^ 5 / 120) ∧
    (1 - b ^ 2 / 2 + b ^ 4 / 24 - b ^ 6 / 720 ≤ Real.cos (Real.pi * q) ∧
      Real.cos (Real.pi * q) ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 + a ^ 8 / 40320) := by
  have h3 : b < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hb0 : 0 ≤ b := ha.trans (h1.trans h2)
  exact ⟨⟨(taylor_seven_le_sin ha).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h1),
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h3.le h2).trans
        (sin_le_taylor_five hb0)⟩,
    (taylor_six_le_cos hb0).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (ha.trans h1) (by linarith [Real.pi_pos]) h2),
    (Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) h1).trans
      (cos_le_taylor_eight ha)⟩

variable {x w : ℝ}

/-- Far from the middle the real potential is below `0.4991`. -/
theorem realValue_edge_le (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) (hw : 31 / 100 ≤ |w|)
    (hw' : |w| ≤ x / 2) : realValue x w ≤ 4991 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpi := Real.pi_pos
  refine (realValue_le_of_abs_le (v := 31 / 100) hx' (by norm_num [hw]) hw').trans ?_
  refine (realValue_le_tangent (x₀ := 5 / 6) (by norm_num) hx (by linarith) hx' (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, hs2⟩, -⟩ := sin_cos_pi_mul_mem (q := 3 / 25) (a := 37699 / 100000) (b := 377 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1 hs2
  have ec : Real.cos (2 * Real.pi * (31 / 100)) = -Real.sin (Real.pi * (3 / 25)) := by
    rw [show 2 * Real.pi * (31 / 100) = Real.pi * (3 / 25) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two]
  have e56 : Real.pi * (5 / 6) = Real.pi - Real.pi / 6 := by ring
  have hc : Real.cos (Real.pi * (5 / 6)) = -(Real.sqrt 3 / 2) := by
    rw [e56, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hq1 : (173205 / 100000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hq2 : Real.sqrt 3 ≤ 173206 / 100000 := Real.sqrt_le_iff.2 (by norm_num)
  have hs : Real.sin (Real.pi * (5 / 6)) = 1 / 2 := by
    rw [e56, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hk : 0 ≤ realSlope (5 / 6) (31 / 100) ∧ realSlope (5 / 6) (31 / 100) ≤ 6 / 1000 := by
    rw [realSlope, hs, ec, hc]
    set D := 2 * (-Real.sin (Real.pi * (3 / 25)) - -(Real.sqrt 3 / 2)) with hD
    have hD1 : D ≤ 1 := by rw [hD]; linarith
    have hD2 : (989 / 1000 : ℝ) ≤ D := by rw [hD]; linarith
    have hl := Real.log_nonpos (by linarith) hD1
    have hl' := Real.one_sub_inv_le_log_of_pos (show 0 < D by linarith)
    have hinv : D⁻¹ ≤ 1000 / 989 := by
      rw [← inv_div]
      exact inv_anti₀ (by norm_num) hD2
    norm_num
    constructor <;> linarith
  obtain ⟨u1, -, -, -, -, -, -, -, -, -, -, u8, -, -⟩ := lobachevsky_upper_values
  obtain ⟨-, l41, -⟩ := lobachevsky_lower_values
  have hval : realValue (5 / 6) (31 / 100) ≤ 49800 / 100000 := by
    rw [realValue, div_le_iff₀ hpi, lobachevsky_pi_mul_one_sub (5 / 6),
      lobachevsky_pi_mul_one_sub (5 / 6 / 2 + 31 / 100)]
    norm_num at u1 u8 l41 ⊢
    linarith
  rcases le_total x (5 / 6) with h | h
  · linarith [mul_nonneg hk.1 (sub_nonneg.2 h)]
  · linarith [mul_le_mul hk.2 (show x - 5 / 6 ≤ 1 / 6 by linarith) (sub_nonneg.2 h) (by norm_num)]

/-- To the left of `0.632` the real potential is below `0.4977`. -/
theorem realValue_left_le (hx : 1 / 2 ≤ x) (hx' : x ≤ 79 / 125) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 4977 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 0) (by linarith) (by simp) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 79 / 125) le_rfl hx (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, -⟩, -⟩ := sin_cos_pi_mul_mem (q := 46 / 125) (a := 11561 / 10000)
    (b := 115611 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1
  have es : Real.sin (Real.pi * (79 / 125)) = Real.sin (Real.pi * (46 / 125)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have hc : Real.cos (Real.pi * (79 / 125)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hk : 0 ≤ realSlope (79 / 125) 0 := by
    refine realSlope_nonneg_of_le (by simp; linarith) ?_
    rw [mul_zero, Real.cos_zero, es]
    have := pow_le_pow_left₀ (n := 6) (by norm_num) (show (3 / 2 : ℝ) ≤
      2 * Real.sin (Real.pi * (46 / 125)) by linarith)
    have := Real.neg_one_le_cos (Real.pi * (79 / 125))
    norm_num at this ⊢
    linarith
  obtain ⟨-, -, -, u46, u79, -, -, -, -, -, -, -, -, -⟩ := lobachevsky_upper_values
  have hval : realValue (79 / 125) 0 ≤ 4977 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (79 / 125)]
    norm_num at u46 u79 ⊢
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.2 hx')]

/-- Left of `1/2` the real potential is below `0.33`. -/
theorem realValue_half_le (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 33 / 100 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  have a1 := lobachevsky_le_max (a := x / 2 + w) (by linarith) (by linarith)
  have a2 := lobachevsky_le_max (a := x / 2 - w) (by linarith) (by linarith)
  have a3 : 0 ≤ lobachevsky (Real.pi * x) := by
    rcases hx.eq_or_lt with h | h
    · simp [← h, lobachevsky]
    rcases hx'.eq_or_lt with h' | h'
    · rw [h', mul_one_div, lobachevsky, integral_log_abs_two_mul_sin_pi_div_two, neg_zero]
    exact (lobachevsky_pos (by positivity) (by nlinarith [Real.pi_pos])).le
  rw [realValue, div_le_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d6]

/-- To the right of `0.907` the real potential is below `0.4954`. -/
theorem realValue_right_le (hx : 907 / 1000 ≤ x) (hx' : x ≤ 1) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 4954 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 0) hx' (by simp) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 907 / 1000) le_rfl (by linarith) (by linarith) hx'
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, hs2⟩, hc1, -⟩ := sin_cos_pi_mul_mem (q := 93 / 1000) (a := 913 / 3125)
    (b := 29217 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1 hs2 hc1
  have es : Real.sin (Real.pi * (907 / 1000)) = Real.sin (Real.pi * (93 / 1000)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have ec : Real.cos (Real.pi * (907 / 1000)) = -Real.cos (Real.pi * (93 / 1000)) := by
    rw [← Real.cos_pi_sub]; ring_nf
  have hk : realSlope (907 / 1000) 0 ≤ 0 := by
    refine realSlope_nonpos_of_le (by norm_num) (by norm_num) ?_
    rw [mul_zero, Real.cos_zero, es, ec]
    have := pow_le_pow_left₀ (n := 6) (by linarith) (show
      2 * Real.sin (Real.pi * (93 / 1000)) ≤ 1 by linarith)
    norm_num at this ⊢
    linarith
  obtain ⟨-, -, -, -, -, u93, u907, -, -, -, -, -, -, -⟩ := lobachevsky_upper_values
  have hval : realValue (907 / 1000) 0 ≤ 4954 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (907 / 1000)]
    norm_num at u93 u907 ⊢
    linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.2 hx)]

/-- The maximum of the real potential is below `0.6144`. -/
theorem realValue_le_max (hx : 63 / 100 ≤ x) (hx' : x ≤ 1) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 6145 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 0) hx' (by simp) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 197 / 250) le_rfl (by linarith) (by linarith) hx'
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, hs2⟩, hc1, hc2⟩ := sin_cos_pi_mul_mem (q := 53 / 250) (a := 66601 / 100000)
    (b := 33301 / 50000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1 hs2 hc1 hc2
  have es : Real.sin (Real.pi * (197 / 250)) = Real.sin (Real.pi * (53 / 250)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have ec : Real.cos (Real.pi * (197 / 250)) = -Real.cos (Real.pi * (53 / 250)) := by
    rw [← Real.cos_pi_sub]; ring_nf
  set S := 2 * Real.sin (Real.pi * (53 / 250)) with hS
  set D := 2 * (1 + Real.cos (Real.pi * (53 / 250))) with hD
  have hk : realSlope (197 / 250) 0 ≤ 0 ∧ -(8 / 1000) ≤ realSlope (197 / 250) 0 := by
    have hS1 : (12352 / 10000 : ℝ) ≤ S := by rw [hS]; linarith
    have hS2 : S ≤ 12363 / 10000 := by rw [hS]; linarith
    have hD1 : (3572 / 1000 : ℝ) ≤ D := by rw [hD]; linarith
    have hD2 : D ≤ 3574 / 1000 := by rw [hD]; linarith
    have p1 := pow_le_pow_left₀ (n := 6) (by linarith) hS2
    have p2 := pow_le_pow_left₀ (n := 6) (by norm_num) hS1
    refine ⟨realSlope_nonpos_of_le (by norm_num) (by norm_num) ?_, ?_⟩
    · rw [mul_zero, Real.cos_zero, es, ec, ← hS, sub_neg_eq_add, ← hD]
      norm_num at p1
      linarith
    · rw [realSlope, mul_zero, Real.cos_zero, es, ec, ← hS, sub_neg_eq_add, ← hD]
      have := Real.one_sub_inv_le_log_of_pos (show 0 < S ^ 6 / D by positivity)
      rw [Real.log_div (by positivity) (by linarith), Real.log_pow] at this
      have hinv : (S ^ 6 / D)⁻¹ ≤ 1016 / 1000 := by
        rw [inv_div, div_le_iff₀ (by positivity)]
        norm_num at p2
        linarith
      push_cast at this
      linarith
  obtain ⟨-, u53, u197, -, -, -, -, -, -, -, -, -, -, -⟩ := lobachevsky_upper_values
  have hval : realValue (197 / 250) 0 ≤ 6131 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (197 / 250)]
    norm_num at u53 u197 ⊢
    linarith
  rcases le_total x (197 / 250) with h | h
  · linarith [mul_le_mul (neg_le.1 hk.2) (show 197 / 250 - x ≤ 158 / 1000 by linarith)
      (sub_nonneg.2 h) (by norm_num)]
  · linarith [mul_nonpos_of_nonpos_of_nonneg hk.1 (sub_nonneg.2 h)]

/-- To the left of `0.67` the real potential is below `0.5428`. -/
theorem realValue_le_of_le (hx : 1 / 2 ≤ x) (hx' : x ≤ 67 / 100) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 5428 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 0) (by linarith) (by simp) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 67 / 100) le_rfl hx (by linarith) (by linarith) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, -⟩, -⟩ := sin_cos_pi_mul_mem (q := 33 / 100) (a := 12959 / 12500)
    (b := 103673 / 100000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1
  have es : Real.sin (Real.pi * (67 / 100)) = Real.sin (Real.pi * (33 / 100)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have hc : Real.cos (Real.pi * (67 / 100)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
  have hk : 0 ≤ realSlope (67 / 100) 0 := by
    refine realSlope_nonneg_of_le (by simp; linarith) ?_
    rw [mul_zero, Real.cos_zero, es]
    have := pow_le_pow_left₀ (n := 6) (by norm_num) (show (3 / 2 : ℝ) ≤
      2 * Real.sin (Real.pi * (33 / 100)) by linarith)
    have := Real.neg_one_le_cos (Real.pi * (67 / 100))
    norm_num at this ⊢
    linarith
  obtain ⟨-, -, -, -, -, -, -, u33, u67, -, -, -, -, -⟩ := lobachevsky_upper_values
  have hval : realValue (67 / 100) 0 ≤ 5428 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (67 / 100)]
    norm_num at u33 u67 ⊢
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.2 hx')]

/-- To the right of `0.88` the real potential is below `0.5479`. -/
theorem realValue_le_of_ge (hx : 22 / 25 ≤ x) (hx' : x ≤ 1) (hw : |w| ≤ x / 2) :
    realValue x w ≤ 5479 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 0) hx' (by simp) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 22 / 25) le_rfl (by linarith) (by linarith) hx'
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, hs2⟩, hc1, -⟩ := sin_cos_pi_mul_mem (q := 3 / 25) (a := 37699 / 100000)
    (b := 377 / 1000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1 hs2 hc1
  have es : Real.sin (Real.pi * (22 / 25)) = Real.sin (Real.pi * (3 / 25)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have ec : Real.cos (Real.pi * (22 / 25)) = -Real.cos (Real.pi * (3 / 25)) := by
    rw [← Real.cos_pi_sub]; ring_nf
  have hk : realSlope (22 / 25) 0 ≤ 0 := by
    refine realSlope_nonpos_of_le (by norm_num) (by norm_num) ?_
    rw [mul_zero, Real.cos_zero, es, ec]
    have := pow_le_pow_left₀ (n := 6) (by linarith) (show
      2 * Real.sin (Real.pi * (3 / 25)) ≤ 1 by linarith)
    norm_num at this ⊢
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, u3, u11, -, -, -⟩ := lobachevsky_upper_values
  have hval : realValue (22 / 25) 0 ≤ 5479 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (22 / 25)]
    norm_num at u3 u11 ⊢
    linarith
  linarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.2 hx)]

/-- For `x ≤ 0.764` and `|w| ≥ 0.265` the real potential is below `0.5093`. -/
theorem realValue_corner_le (hx : 53 / 100 ≤ x) (hx' : x ≤ 191 / 250) (hw0 : 53 / 200 ≤ |w|)
    (hw : |w| ≤ x / 2) : realValue x w ≤ 5093 / 10000 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine (realValue_le_of_abs_le (v := 53 / 200) (by linarith) (by norm_num [hw0]) hw).trans ?_
  refine (realValue_le_tangent (x₀ := 191 / 250) (by norm_num) (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  obtain ⟨⟨hs1, -⟩, -⟩ := sin_cos_pi_mul_mem (q := 59 / 250) (a := 74141 / 100000)
    (b := 37071 / 50000) (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at hs1
  have es : Real.sin (Real.pi * (191 / 250)) = Real.sin (Real.pi * (59 / 250)) := by
    rw [← Real.sin_pi_sub]; ring_nf
  have hk : 0 ≤ realSlope (191 / 250) (53 / 200) := by
    have hlt : Real.cos (Real.pi * (191 / 250)) < Real.cos (2 * Real.pi * (53 / 200)) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    refine realSlope_nonneg_of_le (sub_pos.2 hlt) ?_
    have hc : Real.cos (2 * Real.pi * (53 / 200)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have := pow_le_pow_left₀ (n := 6) (by norm_num) (show (134 / 100 : ℝ) ≤
      2 * Real.sin (Real.pi * (59 / 250)) by linarith)
    have := Real.neg_one_le_cos (Real.pi * (191 / 250))
    rw [es]
    norm_num at this ⊢
    linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, u59, u117⟩ := lobachevsky_upper_values
  obtain ⟨-, -, l353⟩ := lobachevsky_lower_values
  have hval : realValue (191 / 250) (53 / 200) ≤ 5093 / 10000 := by
    rw [realValue, div_le_iff₀ Real.pi_pos, lobachevsky_pi_mul_one_sub (191 / 250),
      lobachevsky_pi_mul_one_sub (191 / 250 / 2 + 53 / 200)]
    norm_num at u59 u117 l353 ⊢
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.2 hx')]

end Canon.SixOne

end
