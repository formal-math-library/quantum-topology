import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The profile of the colour coefficients of a Whitehead double

With `φ x = -Λ (π x) / π`, whose derivative is `log |2 sin π x|`, the terms of the colour
coefficients of a Whitehead double grow like `exp (N (φ y - 2 φ x - 2 φ (y - x)))`. This profile is
at most `4 Λ (π / 4) / π` less a square about `(x, y) = (1/4, 1/2)`, and near there it is that
quadratic up to a cubic.

## Main results

* `Canon.WhiteheadDouble.profile_le`
* `Canon.WhiteheadDouble.abs_profile_sub_le`
-/

noncomputable section

open Real Set

namespace Canon.WhiteheadDouble

/-- The integral of `log |2 sin π t|` from `0` to `x`. -/
def sineIntegral (x : ℝ) : ℝ := -(lobachevsky (π * x) / π)

/-- The exponential rate of a term: `x` stands for the inner, `y` for the outer index. -/
def profile (y x : ℝ) : ℝ := sineIntegral y - 2 * sineIntegral x - 2 * sineIntegral (y - x)

/-- The rate `4 Λ (π / 4) / π` of the largest term. -/
def topRate : ℝ := 4 * lobachevsky (π / 4) / π

theorem sin_pi_mul_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (mul_lt_of_lt_one_right pi_pos h1)

theorem continuous_sineIntegral : Continuous sineIntegral :=
  ((continuous_lobachevsky.comp
    (continuous_const.mul continuous_id)).div_const π).neg

theorem hasDerivAt_sineIntegral {x : ℝ} (h : sin (π * x) ≠ 0) :
    HasDerivAt sineIntegral (log |2 * sin (π * x)|) x := by
  refine ((((hasDerivAt_lobachevsky_of_sin_ne_zero h).comp x
    ((hasDerivAt_id x).const_mul π)).div_const π).neg).congr_deriv ?_
  simp
  field_simp

theorem hasDerivAt_log_two_sin {x : ℝ} (h : sin (π * x) ≠ 0) :
    HasDerivAt (fun x => log |2 * sin (π * x)|) (π * (cos (π * x) / sin (π * x))) x := by
  simp only [log_abs]
  refine (((((hasDerivAt_id x).const_mul π).sin).const_mul 2).log ?_).congr_deriv ?_
  · simpa using h
  · simp
    field_simp

/-- A function whose slope, read towards `x₀`, falls at least linearly lies below a parabola. -/
theorem le_sub_sq_of_deriv_mul_le {h h' : ℝ → ℝ} {a b x₀ c : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hcont : ContinuousOn h (Icc a b)) (hder : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x)
    (hle : ∀ x ∈ Ioo a b, h' x * (x - x₀) ≤ -c * (x - x₀) ^ 2) {x : ℝ} (hx : x ∈ Icc a b) :
    h x ≤ h x₀ - c / 2 * (x - x₀) ^ 2 := by
  set k : ℝ → ℝ := fun t => h t + c / 2 * (t - x₀) ^ 2
  have hk : ∀ t ∈ Ioo a b, HasDerivAt k (h' t + c * (t - x₀)) t := fun t ht => by
    refine ((hder t ht).add ((((hasDerivAt_id t).sub_const x₀).pow 2).const_mul (c / 2))
      ).congr_deriv ?_
    simp; ring
  have hkc : ContinuousOn k (Icc a b) := hcont.add (by fun_prop)
  suffices k x ≤ k x₀ by simp only [k, sub_self] at this; linarith
  rcases lt_trichotomy x x₀ with hlt | rfl | hlt
  · have hm : MonotoneOn k (Icc x x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hkc.mono (Icc_subset_Icc hx.1 hx₀.2))
        (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht <;>
        have ht' : t ∈ Ioo a b := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hx₀.2⟩
      · exact (hk t ht').differentiableAt.differentiableWithinAt
      · rw [(hk t ht').deriv]
        have := hle t ht'
        nlinarith [ht.2]
    exact hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
  · exact le_rfl
  · have hm : AntitoneOn k (Icc x₀ x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hkc.mono (Icc_subset_Icc hx₀.1 hx.2))
        (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht <;>
        have ht' : t ∈ Ioo a b := ⟨hx₀.1.trans_lt ht.1, ht.2.trans_le hx.2⟩
      · exact (hk t ht').differentiableAt.differentiableWithinAt
      · rw [(hk t ht').deriv]
        have := hle t ht'
        nlinarith [ht.1]
    exact hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le

/-- A function with linearly bounded derivative about `x₀` stays quadratically close. -/
theorem abs_sub_le_of_abs_deriv_le {h h' : ℝ → ℝ} {x₀ C x : ℝ}
    (hder : ∀ t ∈ uIcc x₀ x, HasDerivAt h (h' t) t)
    (hb : ∀ t ∈ uIcc x₀ x, |h' t| ≤ C) : |h x - h x₀| ≤ C * |x - x₀| :=
  (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hder t ht).hasDerivWithinAt) (fun t ht => hb t ht) left_mem_uIcc right_mem_uIcc

/-- The rate along the middle line `x = y / 2`. -/
theorem profile_half (y : ℝ) :
    profile y (y / 2) = sineIntegral y - 4 * sineIntegral (y / 2) := by
  rw [profile, sub_half]; ring

theorem profile_center : profile (1 / 2) (1 / 4) = topRate := by
  have h : lobachevsky (π * (1 / 2)) = 0 := by
    have := lobachevsky_pi_sub (π / 2)
    rw [sub_half] at this
    rw [show π * (1 / 2) = π / 2 by ring]
    linarith
  rw [profile, show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num]
  simp only [sineIntegral, topRate, h, show π * (1 / 4) = π / 4 by ring]
  ring

/-- The slope along the middle line is `log (cot (π y / 2))`. -/
theorem hasDerivAt_profile_half {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt (fun y => profile y (y / 2))
      (log |2 * sin (π * y)| - 2 * log |2 * sin (π * (y / 2))|) y := by
  simp only [profile_half]
  refine ((hasDerivAt_sineIntegral (sin_pi_mul_pos h0 h1).ne').sub
    (((hasDerivAt_sineIntegral (sin_pi_mul_pos (half_pos h0) (by linarith)).ne').comp y
      ((hasDerivAt_id y).div_const 2)).const_mul 4)).congr_deriv ?_
  simp; ring

theorem hasDerivAt_profile_half_slope {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt (fun y => log |2 * sin (π * y)| - 2 * log |2 * sin (π * (y / 2))|)
      (-(π / sin (π * y))) y := by
  have hs := (sin_pi_mul_pos h0 h1).ne'
  have hh := (sin_pi_mul_pos (half_pos h0) (by linarith : y / 2 < 1)).ne'
  refine ((hasDerivAt_log_two_sin hs).sub (((hasDerivAt_log_two_sin hh).comp y
    ((hasDerivAt_id y).div_const 2)).const_mul 2)).congr_deriv ?_
  have e2 : sin (π * y) = 2 * sin (π * (y / 2)) * cos (π * (y / 2)) := by
    rw [← sin_two_mul]; ring_nf
  have e3 : cos (π * y) = 2 * cos (π * (y / 2)) ^ 2 - 1 := by
    rw [← cos_two_mul]; ring_nf
  have hc : cos (π * (y / 2)) ≠ 0 := fun h => hs (by rw [e2, h, mul_zero])
  rw [e2, e3]
  field_simp
  ring

theorem profile_half_slope_center :
    log |2 * sin (π * (1 / 2))| - 2 * log |2 * sin (π * (1 / 2 / 2))| = 0 := by
  rw [show π * (1 / 2) = π / 2 by ring, show π * (1 / 2 / 2) = π / 4 by ring, sin_pi_div_two,
    sin_pi_div_four, show (2 : ℝ) * (√2 / 2) = √2 by ring, abs_of_pos (sqrt_pos.2 two_pos),
    log_sqrt two_pos.le, mul_one, abs_two]
  ring

/-- On the middle line the profile lies below the parabola with second derivative `-π`. -/
theorem profile_half_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    profile y (y / 2) ≤ topRate - π / 2 * (y - 1 / 2) ^ 2 := by
  set s := fun y => log |2 * sin (π * y)| - 2 * log |2 * sin (π * (y / 2))| with hs
  have hc : profile (1 / 2) (1 / 2 / 2) = topRate := by
    rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, profile_center]
  rw [← hc]
  refine le_sub_sq_of_deriv_mul_le (h := fun y => profile y (y / 2)) (h' := s) (a := 0) (b := 1)
    (by norm_num) ?_ (fun t ht => hasDerivAt_profile_half ht.1 ht.2) (fun t ht => ?_) ⟨h0, h1⟩
  · simp only [profile_half]
    exact (continuous_sineIntegral.sub
      ((continuous_sineIntegral.comp (continuous_id.div_const 2)).const_mul 4)).continuousOn
  have hs0 : s (1 / 2) = 0 := profile_half_slope_center
  have key : ∀ u v, 0 < u → u ≤ v → v < 1 → π * (v - u) ≤ s u - s v := by
    intro u v hu huv hv
    have hd : ∀ r ∈ Icc u v, HasDerivAt s (-(π / sin (π * r))) r := fun r hr =>
      hasDerivAt_profile_half_slope (hu.trans_le hr.1) (hr.2.trans_lt hv)
    have := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le (C := -π)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => ((hd r (interior_subset hr)).differentiableAt).differentiableWithinAt)
      (fun r hr => by
        have hr' := interior_subset hr
        rw [(hd r hr').deriv, neg_le_neg_iff,
          le_div_iff₀ (sin_pi_mul_pos (hu.trans_le hr'.1) (hr'.2.trans_lt hv))]
        exact mul_le_of_le_one_right pi_pos.le (sin_le_one _))
      u (left_mem_Icc.2 huv) v (right_mem_Icc.2 huv) huv
    linarith
  rcases le_total t (1 / 2) with h | h
  · have := key t (1 / 2) ht.1 h (by norm_num)
    rw [hs0] at this
    nlinarith
  · have := key (1 / 2) t (by norm_num) h ht.2
    rw [hs0] at this
    nlinarith

/-- The slope in the inner index. -/
theorem hasDerivAt_profile {y x : ℝ} (h0 : 0 < x) (h1 : x < y) (hy : y ≤ 1) :
    HasDerivAt (profile y)
      (2 * log |2 * sin (π * (y - x))| - 2 * log |2 * sin (π * x)|) x := by
  show HasDerivAt (fun x => sineIntegral y - 2 * sineIntegral x - 2 * sineIntegral (y - x)) _ x
  refine (((hasDerivAt_sineIntegral (sin_pi_mul_pos h0 (h1.trans_le hy)).ne').const_mul 2).const_sub
    (sineIntegral y) |>.sub (((hasDerivAt_sineIntegral
      (sin_pi_mul_pos (sub_pos.2 h1) (by linarith)).ne').comp x
        ((hasDerivAt_id x).const_sub y)).const_mul 2)).congr_deriv ?_
  simp; ring

theorem hasDerivAt_profile_slope {y x : ℝ} (h0 : 0 < x) (h1 : x < y) (hy : y ≤ 1) :
    HasDerivAt (fun x => 2 * log |2 * sin (π * (y - x))| - 2 * log |2 * sin (π * x)|)
      (-(2 * π * (sin (π * y) / (sin (π * x) * sin (π * (y - x)))))) x := by
  have hx := (sin_pi_mul_pos h0 (h1.trans_le hy)).ne'
  have hz := (sin_pi_mul_pos (sub_pos.2 h1) (by linarith : y - x < 1)).ne'
  refine (((hasDerivAt_log_two_sin hz).comp x ((hasDerivAt_id x).const_sub y)).const_mul 2 |>.sub
    ((hasDerivAt_log_two_sin hx).const_mul 2)).congr_deriv ?_
  rw [show π * y = π * x + π * (y - x) by ring, sin_add]
  field_simp
  ring

/-- The profile lies below a paraboloid about `(1/4, 1/2)`. -/
theorem profile_le {y x : ℝ} (hy1 : y ≤ 1) (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    profile y x ≤ topRate - π / 2 * (y - 1 / 2) ^ 2 - π * sin (π * y) * (x - y / 2) ^ 2 := by
  have hy0 : 0 ≤ y := hx0.trans hxy
  have h := le_sub_sq_of_deriv_mul_le (h := profile y) (a := 0) (b := y) (x₀ := y / 2)
    (c := 2 * π * sin (π * y))
    (h' := fun x => 2 * log |2 * sin (π * (y - x))| - 2 * log |2 * sin (π * x)|)
    ⟨by linarith, by linarith⟩
    (((continuous_const.sub (continuous_sineIntegral.const_mul 2)).sub
      ((continuous_sineIntegral.comp (continuous_const.sub continuous_id)).const_mul 2)
        ).continuousOn)
    (fun t ht => hasDerivAt_profile ht.1 ht.2 hy1) (fun t ht => ?_) ⟨hx0, hxy⟩
  · have := profile_half_le hy0 hy1
    linarith
  set s := fun x => 2 * log |2 * sin (π * (y - x))| - 2 * log |2 * sin (π * x)| with hs
  have hs0 : s (y / 2) = 0 := by simp [hs, sub_half]
  have key : ∀ u v, 0 < u → u ≤ v → v < y → 2 * π * sin (π * y) * (v - u) ≤ s u - s v := by
    intro u v hu huv hv
    have hd := fun r (hr : r ∈ Icc u v) =>
      hasDerivAt_profile_slope (y := y) (hu.trans_le hr.1) (hr.2.trans_lt hv) hy1
    have := (convex_Icc u v).image_sub_le_mul_sub_of_deriv_le (C := -(2 * π * sin (π * y)))
      (f := s) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => ((hd r (interior_subset hr)).differentiableAt).differentiableWithinAt)
      (fun r hr => by
        obtain ⟨hr1, hr2⟩ := interior_subset hr
        rw [(hd r ⟨hr1, hr2⟩).deriv, neg_le_neg_iff]
        have h1 := sin_pi_mul_pos (hu.trans_le hr1) ((hr2.trans_lt hv).trans_le hy1)
        have h2 := sin_pi_mul_pos (x := y - r) (by linarith) (by linarith)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [le_div_iff₀ (mul_pos h1 h2)]
        refine mul_le_of_le_one_right (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hy0)
          (mul_le_of_le_one_right pi_pos.le hy1)) ?_
        exact mul_le_one₀ (sin_le_one _) h2.le (sin_le_one _))
      u (left_mem_Icc.2 huv) v (right_mem_Icc.2 huv) huv
    linarith
  show s t * (t - y / 2) ≤ _
  rcases le_total t (y / 2) with h | h
  · have := key t (y / 2) ht.1 h (by linarith [ht.1, ht.2])
    rw [hs0] at this
    nlinarith
  · have := key (y / 2) t (by linarith [ht.1, ht.2]) h ht.2
    rw [hs0] at this
    nlinarith

/-- Near the centre the profile is its quadratic part up to a cubic. -/
theorem abs_profile_sub_le {u v : ℝ} (hu : |u| ≤ 1 / 16) (hv : |v| ≤ 1 / 16) :
    |profile (1 / 2 + u) ((1 / 2 + u) / 2 + v) - (topRate - π / 2 * u ^ 2 - 2 * π * v ^ 2)| ≤
      150 * (|u| + |v|) ^ 3 := by
  set y := 1 / 2 + u with hy
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  have hπ := pi_le_four
  have hA : |profile y (y / 2) - (topRate - π / 2 * u ^ 2)| ≤ 20 * |u| ^ 3 := by
    have hmem : ∀ t ∈ uIcc (1 / 2) y, 7 / 16 ≤ t ∧ t ≤ 9 / 16 ∧ |t - 1 / 2| ≤ |u| := by
      intro t ht
      have h := abs_sub_left_of_mem_uIcc ht
      rw [show y - 1 / 2 = u by ring] at h
      exact ⟨by linarith [abs_le.1 h], by linarith [abs_le.1 h], h⟩
    set s := fun y => log |2 * sin (π * y)| - 2 * log |2 * sin (π * (y / 2))|
    have hs0 : s (1 / 2) = 0 := profile_half_slope_center
    have hder : ∀ t ∈ uIcc (1 / 2) y,
        HasDerivAt (fun t => profile t (t / 2) + π / 2 * (t - 1 / 2) ^ 2)
          (s t + π * (t - 1 / 2)) t := fun t ht => by
      obtain ⟨h1, h2, -⟩ := hmem t ht
      refine ((hasDerivAt_profile_half (by linarith) (by linarith)).add
        ((((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2).const_mul (π / 2))).congr_deriv ?_
      simp [s]; ring
    have hb : ∀ t ∈ uIcc (1 / 2) y, |s t + π * (t - 1 / 2)| ≤ 20 * |u| ^ 2 := by
      intro t ht
      obtain ⟨-, -, h3⟩ := hmem t ht
      have hsub : uIcc (1 / 2) t ⊆ uIcc (1 / 2) y := uIcc_subset_uIcc left_mem_uIcc ht
      have h := abs_sub_le_of_abs_deriv_le (h := fun r => s r + π * (r - 1 / 2))
        (h' := fun r => -(π / sin (π * r)) + π) (x₀ := 1 / 2) (x := t) (C := 20 * |u|)
        (fun r hr => ?_) (fun r hr => ?_)
      · simp only [hs0, sub_self, mul_zero, add_zero, sub_zero] at h
        calc |s t + π * (t - 1 / 2)| ≤ 20 * |u| * |t - 1 / 2| := h
          _ ≤ 20 * |u| * |u| := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = 20 * |u| ^ 2 := by ring
      · obtain ⟨h1, h2, -⟩ := hmem r (hsub hr)
        refine ((hasDerivAt_profile_half_slope (by linarith) (by linarith)).add
          (((hasDerivAt_id r).sub_const (1 / 2 : ℝ)).const_mul π)).congr_deriv ?_
        simp
      · obtain ⟨h1, h2, h3'⟩ := hmem r (hsub hr)
        have hs := sin_pi_mul_pos (x := r) (by linarith) (by linarith)
        have hc : sin (π * r) = cos (π * (r - 1 / 2)) := by
          rw [show π * (r - 1 / 2) = π * r - π / 2 by ring, cos_sub_pi_div_two]
        have hq : 1 - (π * (r - 1 / 2)) ^ 2 / 2 ≤ sin (π * r) := by
          rw [hc]; exact one_sub_sq_div_two_le_cos
        have hle : (r - 1 / 2) ^ 2 ≤ (1 / 16) ^ 2 :=
          (sq_le_sq' (by linarith [abs_le.1 h3']) (by linarith [abs_le.1 h3']))
        have hp2 : π ^ 2 ≤ 16 := by nlinarith [pi_pos]
        have hhalf : 1 / 2 ≤ sin (π * r) := by nlinarith [sq_nonneg π, sq_nonneg (r - 1 / 2)]
        rw [show -(π / sin (π * r)) + π = -(π * (1 - sin (π * r)) / sin (π * r)) by
          field_simp; ring, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg pi_pos.le
            (by linarith [sin_le_one (π * r)])) hs.le), div_le_iff₀ hs]
        have h4 : π * (1 - sin (π * r)) ≤ 4 * (8 * (r - 1 / 2) ^ 2) :=
          mul_le_mul hπ (by nlinarith [sq_nonneg (r - 1 / 2)]) (by linarith [sin_le_one (π * r)])
            (by norm_num)
        have h5 : (r - 1 / 2) ^ 2 ≤ |u| * (1 / 16) := by
          rw [← sq_abs, sq]
          exact mul_le_mul h3' (h3'.trans hu) (abs_nonneg _) (abs_nonneg _)
        nlinarith [abs_nonneg u]
    have h := abs_sub_le_of_abs_deriv_le (x₀ := 1 / 2) (x := y) hder hb
    rw [show y - 1 / 2 = u by ring, show profile (1 / 2) (1 / 2 / 2) = topRate by
      rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, profile_center]] at h
    calc |profile y (y / 2) - (topRate - π / 2 * u ^ 2)|
        = |profile y (y / 2) + π / 2 * u ^ 2 - (topRate + π / 2 * (1 / 2 - 1 / 2) ^ 2)| := by
          ring_nf
      _ ≤ 20 * |u| ^ 2 * |u| := h
      _ = 20 * |u| ^ 3 := by ring
  have hB : |profile y (y / 2 + v) - (profile y (y / 2) - 2 * π * v ^ 2)| ≤
      128 * (|u| + |v|) * |v| ^ 2 := by
    have hmem : ∀ t ∈ uIcc (y / 2) (y / 2 + v), 0 < t ∧ t < y ∧ |t - y / 2| ≤ |v| := by
      intro t ht
      have h := abs_sub_left_of_mem_uIcc ht
      rw [add_sub_cancel_left] at h
      exact ⟨by linarith [abs_le.1 h], by linarith [abs_le.1 h], h⟩
    have hy1 : y ≤ 1 := by linarith
    set s := fun x => 2 * log |2 * sin (π * (y - x))| - 2 * log |2 * sin (π * x)| with hs
    have hder : ∀ t ∈ uIcc (y / 2) (y / 2 + v),
        HasDerivAt (fun t => profile y t + 2 * π * (t - y / 2) ^ 2)
          (s t + 4 * π * (t - y / 2)) t := fun t ht => by
      obtain ⟨h1, h2, -⟩ := hmem t ht
      refine ((hasDerivAt_profile h1 h2 hy1).add
        ((((hasDerivAt_id t).sub_const (y / 2)).pow 2).const_mul (2 * π))).congr_deriv ?_
      simp [s]; ring
    have hb : ∀ t ∈ uIcc (y / 2) (y / 2 + v),
        |s t + 4 * π * (t - y / 2)| ≤ 128 * (|u| + |v|) * |v| := by
      intro t ht
      obtain ⟨-, -, h3⟩ := hmem t ht
      have hsub := uIcc_subset_uIcc left_mem_uIcc ht
      have h := abs_sub_le_of_abs_deriv_le (h := fun r => s r + 4 * π * (r - y / 2))
        (h' := fun r => -(2 * π * (sin (π * y) / (sin (π * r) * sin (π * (y - r))))) + 4 * π)
        (x₀ := y / 2) (x := t) (C := 128 * (|u| + |v|))
        (fun r hr => ?_) (fun r hr => ?_)
      · simp only [hs, sub_half, sub_self, mul_zero, add_zero, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      · obtain ⟨h1, h2, -⟩ := hmem r (hsub hr)
        refine ((hasDerivAt_profile_slope h1 h2 hy1).add
          (((hasDerivAt_id r).sub_const (y / 2)).const_mul (4 * π))).congr_deriv ?_
        simp
      · obtain ⟨h1, h2, h3'⟩ := hmem r (hsub hr)
        have e1 : 2 * (sin (π * r) * sin (π * (y - r))) =
            cos (π * (2 * r - y)) + sin (π * u) := by
          rw [← mul_assoc, two_mul_sin_mul_sin, show π * r + π * (y - r) = π * u + π / 2 by
            rw [hy]; ring, cos_add_pi_div_two, sub_neg_eq_add]
          ring_nf
        have e2 : sin (π * y) = cos (π * u) := by
          rw [show π * y = π * u + π / 2 by rw [hy]; ring, sin_add_pi_div_two]
        have hcu := one_sub_sq_div_two_le_cos (x := π * u)
        have hcw := one_sub_sq_div_two_le_cos (x := π * (2 * r - y))
        have hsu : |sin (π * u)| ≤ 4 * |u| := abs_sin_le_abs.trans (by
          rw [abs_mul, abs_of_pos pi_pos]; exact mul_le_mul_of_nonneg_right hπ (abs_nonneg _))
        have hp2 : π ^ 2 ≤ 16 := by nlinarith [pi_pos]
        have hw : |2 * r - y| ≤ 2 * |v| := by
          rw [show 2 * r - y = 2 * (r - y / 2) by ring, abs_mul, abs_two]; linarith
        have hw2 : (π * (2 * r - y)) ^ 2 ≤ 4 * |v| := by
          rw [mul_pow, ← sq_abs (2 * r - y)]
          have hsq : |2 * r - y| ^ 2 ≤ 2 * |v| * (1 / 8) := by
            rw [sq]
            exact mul_le_mul hw (by linarith) (abs_nonneg _) (by positivity)
          exact (mul_le_mul hp2 hsq (sq_nonneg _) (by norm_num)).trans_eq (by ring)
        have hu2' : (π * u) ^ 2 ≤ |u| := by
          rw [mul_pow, ← sq_abs u]
          calc π ^ 2 * |u| ^ 2 ≤ 16 * (|u| * (1 / 16)) :=
                mul_le_mul hp2 (by rw [sq]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg _))
                  (sq_nonneg _) (by norm_num)
            _ = |u| := by ring
        obtain ⟨hsu1, hsu2⟩ := abs_le.1 hsu
        set D := cos (π * (2 * r - y)) + sin (π * u) with hD
        have hDlow : 5 / 8 ≤ D := by linarith
        rw [show -(2 * π * (sin (π * y) / (sin (π * r) * sin (π * (y - r))))) + 4 * π =
          4 * π * (D - cos (π * u)) / D by
            rw [e2, show sin (π * r) * sin (π * (y - r)) = D / 2 by linarith]
            field_simp
            ring]
        have hnum : |D - cos (π * u)| ≤ 5 * (|u| + |v|) := abs_le.2
          ⟨by linarith [cos_le_one (π * u), abs_nonneg v],
            by linarith [cos_le_one (π * (2 * r - y)), abs_nonneg v]⟩
        rw [abs_div, abs_of_pos (by linarith : 0 < D), div_le_iff₀ (by linarith), abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
        calc 4 * π * |D - cos (π * u)| ≤ 4 * 4 * (5 * (|u| + |v|)) :=
              mul_le_mul (by linarith) hnum (abs_nonneg _) (by norm_num)
          _ ≤ 128 * (|u| + |v|) * D := by nlinarith [abs_nonneg u, abs_nonneg v]
    have h := abs_sub_le_of_abs_deriv_le (x₀ := y / 2) (x := y / 2 + v) hder hb
    rw [add_sub_cancel_left] at h
    calc |profile y (y / 2 + v) - (profile y (y / 2) - 2 * π * v ^ 2)|
        = |profile y (y / 2 + v) + 2 * π * v ^ 2 -
            (profile y (y / 2) + 2 * π * (y / 2 - y / 2) ^ 2)| := by ring_nf
      _ ≤ 128 * (|u| + |v|) * |v| * |v| := h
      _ = _ := by ring
  have hu0 := abs_nonneg u
  have hv0 := abs_nonneg v
  calc |profile y (y / 2 + v) - (topRate - π / 2 * u ^ 2 - 2 * π * v ^ 2)|
      ≤ |profile y (y / 2 + v) - (profile y (y / 2) - 2 * π * v ^ 2)| +
          |profile y (y / 2) - (topRate - π / 2 * u ^ 2)| := by
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ ≤ 128 * (|u| + |v|) * |v| ^ 2 + 20 * |u| ^ 3 := add_le_add hB hA
    _ ≤ 128 * (|u| + |v|) * (|u| + |v|) ^ 2 + 20 * (|u| + |v|) ^ 3 := by
        gcongr <;> linarith
    _ ≤ 150 * (|u| + |v|) ^ 3 := by nlinarith [pow_nonneg (add_nonneg hu0 hv0) 3]

end Canon.WhiteheadDouble

end
