import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Saddle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.PochhammerModulus

/-!
# The saddle dominates

On real arguments the potential of `5₂` is at most `3 Λ (π / 6) / π`, and below that by a margin
on the edges of the rectangle `[1/24, 1/3] × [2/3, 23/24]`. The saddle value is closer to the
maximum than that margin, and is not reached on the edges of the rectangle shifted towards the
saddle.

## Main results

* `Canon.FiveTwo.re_potential_real_edge_le`
* `Canon.FiveTwo.re_potential_line_le`
* `Canon.FiveTwo.re_potential_side_le`
* `Canon.FiveTwo.re_potential_diag_le`
* `Canon.FiveTwo.re_potential_saddle_plane_le`
-/

noncomputable section

open Complex Set MeasureTheory

namespace Canon.FiveTwo

/-- The maximum of the real part of the potential on real arguments. -/
def realPeak : ℝ := 3 * lobachevsky (Real.pi / 6) / Real.pi

/-- Lobachevsky's function is monotone up to `π / 6` and antitone from there to `π / 2`. -/
theorem lobachevsky_monotoneOn : MonotoneOn lobachevsky (Icc 0 (Real.pi / 6)) ∧
    AntitoneOn lobachevsky (Icc (Real.pi / 6) (Real.pi / 2)) := by
  have hpi := Real.pi_pos
  refine ⟨monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Real.log |2 * Real.sin t|)
      (convex_Icc _ _) continuous_lobachevsky.continuousOn (fun t ht => ?_) fun t ht => ?_,
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -Real.log |2 * Real.sin t|)
      (convex_Icc _ _) continuous_lobachevsky.continuousOn (fun t ht => ?_) fun t ht => ?_⟩ <;>
    rw [interior_Icc] at ht
  · exact (hasDerivAt_lobachevsky_of_sin_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).ne').hasDerivWithinAt
  · have h0 := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) (by linarith) ht.2
    rw [Real.sin_pi_div_six] at h
    rw [neg_nonneg, abs_of_pos (by linarith)]
    exact Real.log_nonpos (by linarith) (by linarith)
  · exact (hasDerivAt_lobachevsky_of_sin_ne_zero
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne').hasDerivWithinAt
  · have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ht.2.le ht.1
    rw [Real.sin_pi_div_six] at h
    rw [neg_nonpos, abs_of_pos (by linarith)]
    exact Real.log_nonneg (by linarith)

/-- Lobachevsky's function vanishes at `0` and is nonpositive on `[π / 2, π]`. -/
theorem lobachevsky_nonpos {θ : ℝ} (h : Real.pi / 2 ≤ θ) (h' : θ ≤ Real.pi) :
    lobachevsky θ ≤ 0 := by
  have h0 : lobachevsky 0 = 0 := by simp [lobachevsky]
  rw [← sub_sub_cancel Real.pi θ, lobachevsky_pi_sub, neg_nonpos]
  rcases h'.eq_or_lt with rfl | h'
  · rw [sub_self, h0]
  rcases h.eq_or_lt with rfl | h
  · rw [sub_half, lobachevsky, integral_log_abs_two_mul_sin_pi_div_two, neg_zero]
  · exact (lobachevsky_pos (by linarith) (by linarith)).le

/-- A lower bound of the maximum of Lobachevsky's function. -/
theorem le_lobachevsky_pi_div_six : 4988 / 10000 ≤ lobachevsky (Real.pi / 6) := by
  set a := Real.pi / 6 with ha
  have hpos : 0 < a := by positivity
  have hI : ∫ t in (0 : ℝ)..a, Real.log |2 * Real.sin t| ≤
      ∫ t in (0 : ℝ)..a, (Real.log 2 + Real.log t) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hpos.le
      (intervalIntegrable_log_abs_two_mul_sin 0 a)
      (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log') fun t ht => ?_
    have hs : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    rw [← Real.log_mul two_ne_zero ht.1.ne', abs_of_pos (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [Real.sin_le ht.1.le])
  rw [intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log] at hI
  norm_num at hI
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * a by positivity)
  rw [Real.log_mul two_ne_zero hpos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
  have hL : lobachevsky a = -∫ t in (0 : ℝ)..a, Real.log |2 * Real.sin t| := rfl
  simp only [abs_mul, Nat.abs_ofNat] at hL
  have h1 : (523583 / 1000000 : ℝ) ≤ a := by rw [ha]; linarith [Real.pi_gt_d4]
  have h2 : a ≤ 523600 / 1000000 := by rw [ha]; linarith [Real.pi_lt_d4]
  nlinarith

/-- An upper bound of Lobachevsky's function at `π / 24`. -/
theorem lobachevsky_pi_div_twentyFour_le : lobachevsky (Real.pi / 24) ≤ 313 / 1000 := by
  set a := Real.pi / 24 with ha
  have hpos : 0 < a := by positivity
  have h1 : (13089 / 100000 : ℝ) ≤ a := by rw [ha]; linarith [Real.pi_gt_d4]
  have h2 : a ≤ 13091 / 100000 := by rw [ha]; linarith [Real.pi_lt_d4]
  have hI := lobachevsky_le_mul_one_sub_log (c := 199 / 100) (by norm_num) hpos fun t ht => by
    have hc : t ^ 3 ≤ (3 / 100) * t := by
      calc t ^ 3 = t ^ 2 * t := by ring
        _ ≤ 3 / 100 * t := mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) ht.1.le
    exact le_trans (by linarith [Real.sin_gt_sub_cube ht.1, ht.1]) (le_abs_self _)
  have hlog : -(2 * Real.log 2) ≤ Real.log (199 / 100 * a) := by
    rw [← Real.log_rpow two_pos, ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    norm_num
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
  nlinarith [Real.log_two_lt_d9, Real.log_pos one_lt_two]

/-- Lobachevsky's function on `[0, π]` is at most its value at `π / 6`. -/
theorem lobachevsky_le_pi_div_six {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    lobachevsky (Real.pi * x) ≤ lobachevsky (Real.pi / 6) := by
  have hpi := Real.pi_pos
  have hm := le_lobachevsky_pi_div_six
  rcases le_or_gt (Real.pi * x) (Real.pi / 6) with h | h
  · exact lobachevsky_monotoneOn.1 ⟨by positivity, h⟩ (right_mem_Icc.2 (by positivity)) h
  rcases le_or_gt (Real.pi * x) (Real.pi / 2) with h' | h'
  · exact lobachevsky_monotoneOn.2 (left_mem_Icc.2 (by linarith)) ⟨h.le, h'⟩ h.le
  · linarith [lobachevsky_nonpos h'.le (mul_le_of_le_one_right hpi.le hx')]

/-- Outside `(π / 24, π / 3)` Lobachevsky's function stays below its maximum by a margin. -/
theorem lobachevsky_edge_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h : x ≤ 1 / 24 ∨ 1 / 3 ≤ x) :
    lobachevsky (Real.pi * x) ≤ lobachevsky (Real.pi / 6) - 166 / 1000 := by
  have hpi := Real.pi_pos
  have hm := le_lobachevsky_pi_div_six
  rcases h with h | h
  · have h1 : Real.pi * x ≤ Real.pi / 24 := by nlinarith
    have := lobachevsky_monotoneOn.1 ⟨by positivity, by linarith⟩
      ⟨by positivity, by linarith⟩ h1
    linarith [lobachevsky_pi_div_twentyFour_le]
  rcases le_or_gt (Real.pi * x) (Real.pi / 2) with h' | h'
  · have h1 : Real.pi / 3 ≤ Real.pi * x := by nlinarith
    have h2 := lobachevsky_monotoneOn.2 ⟨by linarith, by linarith⟩ ⟨by linarith, h'⟩ h1
    have h3 := regularIdealTetrahedronVolume_eq
    unfold regularIdealTetrahedronVolume at h3
    linarith
  · linarith [lobachevsky_nonpos h'.le (mul_le_of_le_one_right hpi.le hx')]

variable {x u : ℝ}

/-- The real maximum. -/
theorem lobachevsky_combination_le (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (lobachevsky (Real.pi * x) + 2 * lobachevsky (Real.pi * u)) / Real.pi ≤ realPeak := by
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  linarith [lobachevsky_le_pi_div_six hx hx', lobachevsky_le_pi_div_six hu hu']

/-- The margin on the edges. -/
theorem re_potential_real_edge_le (hx : 0 ≤ x) (hx' : x ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : (x ≤ 1 / 24 ∨ 1 / 3 ≤ x) ∨ (u ≤ 1 / 24 ∨ 1 / 3 ≤ u)) :
    (lobachevsky (Real.pi * x) + 2 * lobachevsky (Real.pi * u)) / Real.pi ≤
      realPeak - 528 / 10000 := by
  have h1 := lobachevsky_le_pi_div_six hx hx'
  have h2 := lobachevsky_le_pi_div_six hu hu'
  rw [realPeak, div_sub' Real.pi_ne_zero]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have := Real.pi_lt_d4
  rcases h with h | h
  · linarith [lobachevsky_edge_le hx hx' h]
  · linarith [lobachevsky_edge_le hu hu' h]

/-- The curvature at `1 / 6`. -/
theorem le_curvature_one_div_six {y : ℝ} (hy : |y| ≤ 7 / 100) : 44 / 10 ≤ curvature (1 / 6) y := by
  refine le_trans ?_ (le_curvature (by norm_num) (by norm_num) hy)
  rw [show 2 * Real.pi * (1 / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three, Real.cos_pi_div_three]
  set a := 2 * Real.pi * (7 / 100) with ha
  have h1 : a ^ 2 / 2 ≤ 968 / 10000 := by
    have : a ≤ 43983 / 100000 := by rw [ha]; linarith [Real.pi_lt_d4]
    have : 0 ≤ a := by positivity
    nlinarith
  have h2 : Real.cosh a ≤ 10000 / 9032 := by
    refine (Real.cosh_le_exp_half_sq a).trans ((Real.exp_le_exp.2 h1).trans ?_)
    have := Real.add_one_le_exp (-(968 / 10000 : ℝ))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at this
    linarith
  have h3 : (1732 / 1000 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  rw [le_div_iff₀ (by linarith [Real.one_le_cosh a])]
  nlinarith [Real.pi_gt_d4]

/-- The curvature on the rectangle. -/
theorem one_div_five_le_curvature {x y : ℝ} (hx : 1 / 25 ≤ x) (hx' : x ≤ 7 / 20)
    (hy : |y| ≤ 7 / 100) : 1 / 5 ≤ curvature x y := by
  refine le_trans ?_ (le_curvature (by linarith) (by linarith) hy)
  have hpi := Real.pi_pos
  have hs : 16 / 100 ≤ Real.sin (2 * Real.pi * x) := by
    rcases le_or_gt x (1 / 4) with h | h
    · have := Real.mul_le_sin (x := 2 * Real.pi * x) (by positivity) (by nlinarith)
      rw [show 2 / Real.pi * (2 * Real.pi * x) = 4 * x by field_simp; ring] at this
      linarith
    · have := Real.mul_le_sin (x := Real.pi - 2 * Real.pi * x) (by nlinarith) (by nlinarith)
      rw [Real.sin_pi_sub, show 2 / Real.pi * (Real.pi - 2 * Real.pi * x) = 2 - 4 * x by
        field_simp; ring] at this
      linarith
  set a := 2 * Real.pi * (7 / 100) with ha
  have h2 : Real.cosh a ≤ 112 / 100 := by
    have h1 : a ^ 2 / 2 ≤ 1 / 10 := by
      have : a ≤ 44 / 100 := by rw [ha]; linarith [Real.pi_lt_d4]
      have : 0 ≤ a := by positivity
      nlinarith
    refine (Real.cosh_le_exp_half_sq a).trans ((Real.exp_le_exp.2 h1).trans ?_)
    have := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at this
    linarith
  have h4 := Real.neg_one_le_cos (2 * Real.pi * x)
  have h5 := cos_two_pi_mul_lt_one (x := x) (by linarith) (by linarith)
  rw [le_div_iff₀ (by linarith [Real.one_le_cosh a])]
  nlinarith [Real.pi_gt_three]

variable {t₀ u₀ : ℂ} (hs : IsSaddle t₀ u₀)
include hs

/-- A quadratic bound on the plane through the saddle. -/
theorem re_potential_saddle_plane_le (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20))
    (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25)) :
    (potential (x + t₀.im * I) (u + u₀.im * I)).re ≤
      (potential t₀ u₀).re - 1 / 5 * ((x - t₀.re) ^ 2 + 2 * (u - u₀.re) ^ 2) / 2 := by
  have ht := hs.re_fst
  have hu₀ := hs.re_snd
  refine re_potential_le_of_critical hs.fst hs.snd (by linarith [hx.1]) (by linarith [hx.2])
    (by linarith [hu.1]) (by linarith [hu.2]) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩ (fun a ha => ?_) (fun a ha => ?_)
  · have : a ∈ Icc (1 / 25 : ℝ) (7 / 20) :=
      ordConnected_Icc.uIcc_subset ⟨by linarith [ht.1], by linarith [ht.2]⟩ hx ha
    exact one_div_five_le_curvature this.1 this.2
      (by rw [abs_of_nonneg hs.im_fst.1]; exact hs.im_fst.2)
  · have : a ∈ Icc (13 / 20 : ℝ) (24 / 25) :=
      ordConnected_Icc.uIcc_subset ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩ hu ha
    exact one_div_five_le_curvature (by linarith [this.2]) (by linarith [this.1])
      (by rw [abs_of_nonneg hs.im_snd.1]; exact hs.im_snd.2)

/-- The saddle value is close to the real maximum. -/
theorem realPeak_sub_le : realPeak - 518 / 10000 ≤ (potential t₀ u₀).re := by
  have h1 := re_potential_saddle_plane_le hs (x := 1 / 6) (u := 5 / 6) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hy₁ := hs.im_fst
  have hy₂ := hs.im_snd
  have h2 := le_re_potential_vert (x := 1 / 6) (u := 5 / 6) (y₁ := t₀.im) (y₂ := u₀.im)
    (Y := 7 / 100) (k₁ := 0) (k₂ := 44 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_of_nonneg hy₁.1]; exact hy₁.2) (by rw [abs_of_nonneg hy₂.1]; exact hy₂.2)
    (fun y _ => curvature_nonneg (by norm_num) (by norm_num) y)
    (fun y hy => by rw [show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num]; exact le_curvature_one_div_six hy)
  rw [re_potential_real (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    show Real.pi * (1 / 6) = Real.pi / 6 by ring, show Real.pi * (1 - 5 / 6) = Real.pi / 6 by ring,
    show lobachevsky (Real.pi / 6) + 2 * lobachevsky (Real.pi / 6) =
      3 * lobachevsky (Real.pi / 6) by ring, ← realPeak] at h2
  have hsq : 0 ≤ (1 / 6 - t₀.re) ^ 2 + 2 * (5 / 6 - u₀.re) ^ 2 := by positivity
  have hmono : Real.pi / 3 * u₀.im - 44 / 10 * u₀.im ^ 2 ≤
      Real.pi / 3 * (7 / 100) - 44 / 10 * (7 / 100) ^ 2 := by
    have := Real.pi_gt_three
    nlinarith [mul_nonneg (sub_nonneg.2 hy₂.2)
      (show (0 : ℝ) ≤ Real.pi / 3 - 44 / 10 * (u₀.im + 7 / 100) by linarith [hy₂.2])]
  have := Real.pi_lt_d4
  linarith

omit hs in
/-- A bound near the real rectangle. -/
theorem re_potential_line_le (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20))
    (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25)) {y₁ y₂ : ℝ} (hy : |y₁| + |y₂| = 1 / 20) :
    (potential (x + y₁ * I) (u + y₂ * I)).re - 2 * Real.pi * (1 / 20) ≤
      realPeak - 11 / 100 := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hu1, hu2⟩ := hu
  have h := re_potential_vert_le (x := x) (u := u) (by linarith) (by linarith) (by linarith)
    (by linarith) y₁ y₂
  rw [re_potential_real (by linarith) (by linarith) (by linarith) (by linarith)] at h
  have hA := lobachevsky_combination_le (x := x) (u := 1 - u) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d4
  have hp3 := Real.pi_gt_d4
  have c1 : |Real.pi * (1 / 2 - x + 2 * (u - 1))| ≤ 265 / 100 := by
    rw [abs_mul, abs_of_pos hpi]
    calc Real.pi * |1 / 2 - x + 2 * (u - 1)| ≤ Real.pi * (56 / 100) :=
          mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hpi.le
      _ ≤ _ := by linarith
  have c2 : |2 * Real.pi * (x - u + 1 / 2)| ≤ 265 / 100 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc 2 * Real.pi * |x - u + 1 / 2| ≤ 2 * Real.pi * (42 / 100) :=
          mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
      _ ≤ _ := by linarith
  have d1 : Real.pi * (1 / 2 - x + 2 * (u - 1)) * y₁ ≤ 265 / 100 * |y₁| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right c1 (abs_nonneg _))
  have d2 : 2 * Real.pi * (x - u + 1 / 2) * y₂ ≤ 265 / 100 * |y₂| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right c2 (abs_nonneg _))
  have q1 : y₁ ^ 2 / x ≤ 25 * (|y₁| * (1 / 20)) := by
    rw [div_le_iff₀ (by linarith), ← sq_abs]
    nlinarith [abs_nonneg y₁, abs_nonneg y₂,
      mul_nonneg (mul_nonneg (abs_nonneg y₁) (abs_nonneg y₁)) (sub_nonneg.2 hx1)]
  have q2 : y₂ ^ 2 / (1 - u) ≤ 25 * (|y₂| * (1 / 20)) := by
    rw [div_le_iff₀ (by linarith), ← sq_abs]
    nlinarith [abs_nonneg y₁, abs_nonneg y₂,
      mul_nonneg (mul_nonneg (abs_nonneg y₂) (abs_nonneg y₂))
        (show 0 ≤ 1 - u - 1 / 25 by linarith)]
  rw [mul_div_assoc] at h
  linarith [abs_nonneg y₁, abs_nonneg y₂]

/-- A bound on the weighted short sides through an edge point. -/
theorem re_potential_side_le (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20))
    (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25))
    (he : (x ≤ 1 / 24 ∨ 1 / 3 ≤ x) ∨ (1 - u ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - u))
    {y₁ y₂ : ℝ} (hy : |y₁| + |y₂| = 1 / 20) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    (potential (x + ((s * y₁ : ℝ) : ℂ) * I) (u + ((s * y₂ : ℝ) : ℂ) * I)).re -
      2 * Real.pi * (s / 20) ≤ (potential t₀ u₀).re - 1 / 1000 := by
  have h1 := re_potential_line_le hx hu hy
  have h2 := realPeak_sub_le hs
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hu1, hu2⟩ := hu
  have h := re_potential_vert_le_chord (x := x) (u := u) (by linarith) (by linarith) (by linarith)
    (by linarith) y₁ y₂ hs'
  rw [re_potential_real (by linarith) (by linarith) (by linarith) (by linarith)] at h
  have h3 := re_potential_real_edge_le (x := x) (u := 1 - u) (by linarith) (by linarith)
    (by linarith) (by linarith) he
  have a := mul_le_mul_of_nonneg_left (h3.trans (show _ ≤ (potential t₀ u₀).re - 1 / 1000 by
    linarith)) (sub_nonneg.2 hs'.2)
  have b := mul_le_mul_of_nonneg_left (h1.trans (show _ ≤ (potential t₀ u₀).re - 1 / 1000 by
    linarith)) hs'.1
  linarith

/-- A bound on the edges during the shift to the saddle. -/
theorem re_potential_diag_le (hx : x ∈ Icc (1 / 25 : ℝ) (7 / 20))
    (hu : u ∈ Icc (13 / 20 : ℝ) (24 / 25))
    (he : (x ≤ 1 / 24 ∨ 1 / 3 ≤ x) ∨ (1 - u ≤ 1 / 24 ∨ 1 / 3 ≤ 1 - u))
    {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) :
    (potential (x + ((s * t₀.im : ℝ) : ℂ) * I) (u + ((s * u₀.im : ℝ) : ℂ) * I)).re ≤
      (potential t₀ u₀).re - 1 / 2000 := by
  have h1 := re_potential_saddle_plane_le hs hx hu
  have h2 := realPeak_sub_le hs
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hu1, hu2⟩ := hu
  have ht := hs.re_fst
  have hu₀ := hs.re_snd
  have hd : 1 / 200 ≤ (x - t₀.re) ^ 2 + 2 * (u - u₀.re) ^ 2 := by
    rcases he with (h | h) | (h | h)
    · nlinarith [ht.1, sq_nonneg (u - u₀.re)]
    · nlinarith [ht.2, sq_nonneg (u - u₀.re)]
    · nlinarith [hu₀.2, sq_nonneg (x - t₀.re)]
    · nlinarith [hu₀.1, sq_nonneg (x - t₀.re)]
  have h := re_potential_vert_le_chord (x := x) (u := u) (by linarith) (by linarith) (by linarith)
    (by linarith) t₀.im u₀.im hs'
  rw [re_potential_real (by linarith) (by linarith) (by linarith) (by linarith)] at h
  have h3 := re_potential_real_edge_le (x := x) (u := 1 - u) (by linarith) (by linarith)
    (by linarith) (by linarith) he
  have a := mul_le_mul_of_nonneg_left (h3.trans (show _ ≤ (potential t₀ u₀).re - 1 / 2000 by
    linarith)) (sub_nonneg.2 hs'.2)
  have b := mul_le_mul_of_nonneg_left (h1.trans (show _ ≤ (potential t₀ u₀).re - 1 / 2000 by
    linarith)) hs'.1
  linarith

end Canon.FiveTwo

end
