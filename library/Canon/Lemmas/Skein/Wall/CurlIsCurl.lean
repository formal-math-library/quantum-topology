/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlModel

/-!
# The explicit curl is a curl

The curve `s ↦ (curlFst s, curlSnd s, curlHeight η s)` of `Canon/Lemmas/Skein/Wall/CurlModel.lean`
is a curl in the sense of `Skein.KRel.IsCurl`, with the turning points `∓ 1 / 4` and affine
zones of radius `1 / 16`, and it is injective.

## Main results

* `Skein.KRel.deriv_curlFst_pos_of_lt`, `Skein.KRel.deriv_curlFst_neg`,
  `Skein.KRel.deriv_curlFst_pos_of_gt`: the first coordinate increases up to `-1 / 4`, decreases
  on `[-1 / 4, 1 / 4]` and increases from `1 / 4` on.
* `Skein.KRel.isCurl_curlModel`: the explicit curl is a curl.
* `Skein.KRel.eq_of_curlFst_eq_of_curlHeight_eq`: the first coordinate and the height together
  determine the parameter.
* `Skein.KRel.exists_isCurl_valley`: for every bound of the heights there is a curl whose second
  coordinate decreases at the first turning point and increases at the second one, and whose
  height increases between them.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Skein.KRel

/-! ### The first coordinate -/

theorem hasDerivAt_curlCubic (s : ℝ) : HasDerivAt curlCubic (4 * s ^ 2 - 1 / 4) s := by
  have h : HasDerivAt (fun y : ℝ => 4 / 3 * y ^ 3 - y / 4) (4 / 3 * (3 * s ^ 2) - 1 / 4) s := by
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s
    exact (h1.const_mul (4 / 3)).fun_sub ((hasDerivAt_id s).div_const 4)
  exact h.congr_deriv (by ring)

/-- The derivative of the first coordinate of the curl. -/
theorem hasDerivAt_curlFst (s : ℝ) :
    HasDerivAt curlFst (1 + (deriv (curlBump (5 / 8) (3 / 4)) s * (curlCubic s - s) +
      curlBump (5 / 8) (3 / 4) s * (4 * s ^ 2 - 1 / 4 - 1))) s := by
  have hb : HasDerivAt (curlBump (5 / 8) (3 / 4)) (deriv (curlBump (5 / 8) (3 / 4)) s) s :=
    ((contDiff_curlBump _ _).differentiable (by simp) s).hasDerivAt
  exact (hasDerivAt_id s).add (hb.mul ((hasDerivAt_curlCubic s).sub (hasDerivAt_id s)))

/-- Off `[-3 / 4, 3 / 4]` the first coordinate has derivative `1`. -/
theorem deriv_curlFst_of_lt_abs {s : ℝ} (hs : 3 / 4 < |s|) : deriv curlFst s = 1 := by
  have hev : curlFst =ᶠ[nhds s] id := by
    have hopen : IsOpen {x : ℝ | 3 / 4 < |x|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hs] with x hx
    exact curlFst_of_le_abs (le_of_lt hx)
  rw [hev.deriv_eq, deriv_id]

/-- On `(-5 / 8, 5 / 8)` the first coordinate has the derivative of the cubic. -/
theorem deriv_curlFst_of_abs_lt {s : ℝ} (hs : |s| < 5 / 8) :
    deriv curlFst s = 4 * s ^ 2 - 1 / 4 := by
  have hev : curlFst =ᶠ[nhds s] curlCubic := by
    have hopen : IsOpen {x : ℝ | |x| < 5 / 8} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hs] with x hx
    exact curlFst_of_abs_le (le_of_lt hx)
  rw [hev.deriv_eq, (hasDerivAt_curlCubic s).deriv]

/-- The first coordinate of the curl increases before the first turning point. -/
theorem deriv_curlFst_pos_of_lt {s : ℝ} (hs : s < -(1 / 4)) : 0 < deriv curlFst s := by
  rcases lt_or_ge s (-(3 / 4)) with h | h
  · rw [deriv_curlFst_of_lt_abs (by rw [abs_of_neg (by linarith)]; linarith)]
    exact one_pos
  · rw [(hasDerivAt_curlFst s).deriv]
    have hb0 := curlBump_nonneg (5 / 8) (3 / 4) s
    have hb1 := curlBump_le_one (5 / 8) (3 / 4) s
    have hd := deriv_curlBump_nonneg (a := 5 / 8) (b := 3 / 4) (by norm_num) (by norm_num)
      (by linarith : s < 0)
    have hc : 0 ≤ curlCubic s - s := by
      unfold curlCubic
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -s)
        (by nlinarith : (0 : ℝ) ≤ 5 / 4 - 4 / 3 * s ^ 2)]
    have hq : 0 < 4 * s ^ 2 - 1 / 4 := by nlinarith
    have h1 := mul_nonneg hd hc
    have h2 := mul_nonneg hb0 hq.le
    rcases hb1.eq_or_lt with h3 | h3
    · rw [h3] at h2 ⊢
      linarith
    · nlinarith

/-- The first coordinate of the curl decreases between the two turning points. -/
theorem deriv_curlFst_neg {s : ℝ} (h1 : -(1 / 4) < s) (h2 : s < 1 / 4) : deriv curlFst s < 0 := by
  rw [deriv_curlFst_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)]
  nlinarith

/-- The first coordinate of the curl increases after the second turning point. -/
theorem deriv_curlFst_pos_of_gt {s : ℝ} (hs : 1 / 4 < s) : 0 < deriv curlFst s := by
  rcases lt_or_ge (3 / 4) s with h | h
  · rw [deriv_curlFst_of_lt_abs (by rw [abs_of_pos (by linarith)]; exact h)]
    exact one_pos
  · rw [(hasDerivAt_curlFst s).deriv]
    have hb0 := curlBump_nonneg (5 / 8) (3 / 4) s
    have hb1 := curlBump_le_one (5 / 8) (3 / 4) s
    have hd := deriv_curlBump_nonpos (a := 5 / 8) (b := 3 / 4) (by norm_num) (by norm_num)
      (by linarith : 0 < s)
    have hc : curlCubic s - s ≤ 0 := by
      unfold curlCubic
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s)
        (by nlinarith : (0 : ℝ) ≤ 5 / 4 - 4 / 3 * s ^ 2)]
    have hq : 0 < 4 * s ^ 2 - 1 / 4 := by nlinarith
    have h1 := mul_nonneg_of_nonpos_of_nonpos hd hc
    have h2 := mul_nonneg hb0 hq.le
    rcases hb1.eq_or_lt with h3 | h3
    · rw [h3] at h2 ⊢
      linarith
    · nlinarith

theorem strictMonoOn_curlFst_Iic : StrictMonoOn curlFst (Iic (-(1 / 4) : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) contDiff_curlFst.continuous.continuousOn fun s hs => by
    rw [interior_Iic] at hs
    exact deriv_curlFst_pos_of_lt hs

theorem strictAntiOn_curlFst_Icc : StrictAntiOn curlFst (Icc (-(1 / 4) : ℝ) (1 / 4)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_curlFst.continuous.continuousOn
    fun s hs => by
      rw [interior_Icc] at hs
      exact deriv_curlFst_neg hs.1 hs.2

theorem strictMonoOn_curlFst_Ici : StrictMonoOn curlFst (Ici (1 / 4 : ℝ)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_curlFst.continuous.continuousOn fun s hs => by
    rw [interior_Ici] at hs
    exact deriv_curlFst_pos_of_gt hs

/-- The first coordinate of the curl is odd. -/
theorem curlFst_neg (s : ℝ) : curlFst (-s) = -curlFst s := by
  unfold curlFst curlCubic
  rw [curlBump_neg]
  ring

theorem curlFst_neg_quarter : curlFst (-(1 / 4)) = 1 / 24 := by
  rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
  norm_num [curlCubic]

theorem curlFst_quarter : curlFst (1 / 4) = -(1 / 24) := by
  rw [curlFst_of_abs_le (by rw [abs_of_pos] <;> norm_num)]
  norm_num [curlCubic]

theorem curlFst_neg_half : curlFst (-(1 / 2)) = -(1 / 24) := by
  rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
  norm_num [curlCubic]

theorem curlFst_half : curlFst (1 / 2) = 1 / 24 := by
  rw [curlFst_of_abs_le (by rw [abs_of_pos] <;> norm_num)]
  norm_num [curlCubic]

/-- From `-1 / 2` on the first coordinate is at least its value at the second turning point. -/
theorem neg_le_curlFst {s : ℝ} (hs : -(1 / 2) ≤ s) : -(1 / 24) ≤ curlFst s := by
  rcases le_total s (-(1 / 4)) with h | h
  · rw [← curlFst_neg_half]
    exact strictMonoOn_curlFst_Iic.monotoneOn (mem_Iic.2 (by norm_num)) (mem_Iic.2 h) hs
  · rcases le_total s (1 / 4) with h' | h'
    · rw [← curlFst_quarter]
      exact strictAntiOn_curlFst_Icc.antitoneOn ⟨h, h'⟩ ⟨by norm_num, le_rfl⟩ h'
    · rw [← curlFst_quarter]
      exact strictMonoOn_curlFst_Ici.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 h') h'

/-- Up to `1 / 2` the first coordinate is at most its value at the first turning point. -/
theorem curlFst_le {s : ℝ} (hs : s ≤ 1 / 2) : curlFst s ≤ 1 / 24 := by
  have h := neg_le_curlFst (s := -s) (by linarith)
  rw [curlFst_neg] at h
  linarith

/-! ### The second coordinate and the height -/

theorem deriv_curlSnd_of_mem_neg {s : ℝ} (h1 : -(5 / 8) < s) (h2 : s < -(1 / 8)) :
    deriv curlSnd s = -1 := by
  have hev : curlSnd =ᶠ[nhds s] fun x => -x := by
    filter_upwards [Ioo_mem_nhds h1 h2] with x hx
    exact curlSnd_of_mem_neg hx.1.le hx.2.le
  rw [hev.deriv_eq]
  exact (hasDerivAt_neg s).deriv

theorem deriv_curlSnd_of_mem_pos {s : ℝ} (h1 : 1 / 8 < s) (h2 : s < 5 / 8) :
    deriv curlSnd s = 1 := by
  have hev : curlSnd =ᶠ[nhds s] id := by
    filter_upwards [Ioo_mem_nhds h1 h2] with x hx
    exact curlSnd_of_mem_pos hx.1.le hx.2.le
  rw [hev.deriv_eq, deriv_id]

theorem deriv_curlHeight_of_abs_lt (η : ℝ) {s : ℝ} (hs : |s| < 3 / 2) :
    deriv (curlHeight η) s = η / 2 := by
  have hev : curlHeight η =ᶠ[nhds s] fun x => η / 2 * x := by
    have hopen : IsOpen {x : ℝ | |x| < 3 / 2} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hs] with x hx
    exact curlHeight_of_abs_le η (le_of_lt hx)
  rw [hev.deriv_eq]
  simp

theorem abs_curlSnd_le (s : ℝ) : |curlSnd s| ≤ 1 := by
  by_cases hs : 3 / 4 ≤ |s|
  · rw [curlSnd_of_le_abs hs, abs_zero]
    exact zero_le_one
  · unfold curlSnd
    have h0 := Real.smoothTransition.nonneg (4 * s + 1 / 2)
    have h1 := Real.smoothTransition.le_one (4 * s + 1 / 2)
    rw [abs_mul, abs_mul, abs_of_nonneg (curlBump_nonneg _ _ _)]
    refine mul_le_one₀ (curlBump_le_one _ _ _) (by positivity) ?_
    exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)

theorem abs_curlFst_le {s : ℝ} (hs : |s| ≤ 2) : |curlFst s| ≤ 2 := by
  by_cases h : 3 / 4 ≤ |s|
  · rwa [curlFst_of_le_abs h]
  · obtain ⟨h1, h2⟩ := abs_le.1 (not_le.1 h).le
    have hb0 := curlBump_nonneg (5 / 8) (3 / 4) s
    have hb1 := curlBump_le_one (5 / 8) (3 / 4) s
    have hc1 : curlCubic s ≤ 3 / 4 := by
      unfold curlCubic
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 / 4 - s)
        (by nlinarith [sq_nonneg (s + 3 / 8)] : (0 : ℝ) ≤ s ^ 2 + 3 / 4 * s + 9 / 16)]
    have hc2 : -(3 / 4) ≤ curlCubic s := by
      unfold curlCubic
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + 3 / 4)
        (by nlinarith [sq_nonneg (s - 3 / 8)] : (0 : ℝ) ≤ s ^ 2 - 3 / 4 * s + 9 / 16)]
    have e : curlFst s = (1 - curlBump (5 / 8) (3 / 4) s) * s +
        curlBump (5 / 8) (3 / 4) s * curlCubic s := by
      unfold curlFst
      ring
    rw [e, abs_le]
    constructor <;> nlinarith

/-! ### The curl -/

/-- The explicit curl is a curl, with the turning points `∓ 1 / 4`. -/
theorem isCurl_curlModel {η : ℝ} (hη : 0 < η) :
    IsCurl curlFst curlSnd (curlHeight η) (-(1 / 4)) (1 / 4) (1 / 16) where
  contDiff_fst := contDiff_curlFst
  contDiff_snd := contDiff_curlSnd
  contDiff_height := contDiff_curlHeight η
  eq_of_two_le_abs s hs :=
    ⟨curlFst_of_le_abs (by linarith), curlSnd_of_le_abs (by linarith), curlHeight_of_le_abs η hs⟩
  abs_fst_le _ hs := abs_curlFst_le hs
  abs_snd_le := abs_curlSnd_le
  radius_pos := by norm_num
  zones := by norm_num
  deriv_pos_left _ hs := deriv_curlFst_pos_of_lt hs
  deriv_neg_mid _ h1 h2 := deriv_curlFst_neg h1 h2
  deriv_pos_right _ hs := deriv_curlFst_pos_of_gt hs
  affine_fst s hs := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    rw [curlSnd_of_mem_neg (by linarith) (by linarith),
      curlSnd_of_mem_neg (by norm_num) (by norm_num),
      deriv_curlSnd_of_mem_neg (by norm_num) (by norm_num),
      curlHeight_of_abs_le η (abs_le.2 ⟨by linarith, by linarith⟩),
      curlHeight_of_abs_le η (by rw [abs_neg, abs_of_pos] <;> norm_num),
      deriv_curlHeight_of_abs_lt η (by rw [abs_neg, abs_of_pos] <;> norm_num)]
    constructor <;> ring
  affine_snd s hs := by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    rw [curlSnd_of_mem_pos (by linarith) (by linarith),
      curlSnd_of_mem_pos (by norm_num) (by norm_num),
      deriv_curlSnd_of_mem_pos (by norm_num) (by norm_num),
      curlHeight_of_abs_le η (abs_le.2 ⟨by linarith, by linarith⟩),
      curlHeight_of_abs_le η (by rw [abs_of_pos] <;> norm_num),
      deriv_curlHeight_of_abs_lt η (by rw [abs_of_pos] <;> norm_num)]
    constructor <;> ring
  deriv_snd_ne := by
    rw [deriv_curlSnd_of_mem_neg (by norm_num) (by norm_num),
      deriv_curlSnd_of_mem_pos (by norm_num) (by norm_num)]
    norm_num
  deriv_height_pos := by
    rw [deriv_curlHeight_of_abs_lt η (by rw [abs_neg, abs_of_pos] <;> norm_num),
      deriv_curlHeight_of_abs_lt η (by rw [abs_of_pos] <;> norm_num)]
    exact ⟨by linarith, by linarith⟩
  height := by
    refine ⟨-1, 1, by norm_num, by norm_num, ?_, ?_, fun a ha b hb hab => ?_⟩
    · rw [curlFst_of_le_abs (by rw [abs_neg, abs_one]; norm_num), curlFst_quarter]
      norm_num
    · rw [curlFst_of_le_abs (s := 1) (by rw [abs_one]; norm_num), curlFst_neg_quarter]
      norm_num
    · rw [curlHeight_of_abs_le η (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩),
        curlHeight_of_abs_le η (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)]
      exact mul_lt_mul_of_pos_left hab (by linarith)
  isolated_fst := by
    refine ⟨1 / 1000, by norm_num, fun s hs hX => ?_⟩
    rw [curlFst_neg_quarter] at hX
    rw [curlSnd_of_mem_neg (s := -(1 / 4)) (by norm_num) (by norm_num)]
    obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    have v1 : curlFst (-(5 / 16)) = 115 / 3072 := by
      rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v2 : curlFst (-(3 / 16)) = 39 / 1024 := by
      rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v3 : curlFst (3 / 8) = -(3 / 128) := by
      rw [curlFst_of_abs_le (by rw [abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v4 : curlFst (5 / 8) = 65 / 384 := by
      rw [curlFst_of_abs_le (by rw [abs_of_pos]; norm_num)]
      norm_num [curlCubic]
    rcases le_abs.1 hs with h | h
    · -- `-3 / 16 ≤ s`
      rcases le_total s (1 / 4) with h' | h'
      · have := strictAntiOn_curlFst_Icc.antitoneOn (a := -(3 / 16)) (b := s)
          ⟨by norm_num, by norm_num⟩ ⟨by linarith, h'⟩ (by linarith)
        linarith
      · rcases le_total s (3 / 8) with h'' | h''
        · have := strictMonoOn_curlFst_Ici.monotoneOn (a := s) (b := 3 / 8) (mem_Ici.2 h')
            (mem_Ici.2 (by norm_num)) h''
          linarith
        · rcases le_total s (5 / 8) with h3 | h3
          · rw [curlSnd_of_mem_pos (by linarith) h3, le_abs]
            left
            linarith
          · have := strictMonoOn_curlFst_Ici.monotoneOn (a := 5 / 8) (b := s)
              (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) h3
            linarith
    · -- `s ≤ -5 / 16`
      have := strictMonoOn_curlFst_Iic.monotoneOn (a := s) (b := -(5 / 16))
        (mem_Iic.2 (by linarith)) (mem_Iic.2 (by norm_num)) (by linarith)
      linarith
  isolated_snd := by
    refine ⟨1 / 1000, by norm_num, fun s hs hX => ?_⟩
    rw [curlFst_quarter] at hX
    rw [curlSnd_of_mem_pos (s := 1 / 4) (by norm_num) (by norm_num)]
    obtain ⟨hX1, hX2⟩ := abs_le.1 hX
    have v1 : curlFst (5 / 16) = -(115 / 3072) := by
      rw [curlFst_of_abs_le (by rw [abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v2 : curlFst (3 / 16) = -(39 / 1024) := by
      rw [curlFst_of_abs_le (by rw [abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v3 : curlFst (-(3 / 8)) = 3 / 128 := by
      rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos] <;> norm_num)]
      norm_num [curlCubic]
    have v4 : curlFst (-(5 / 8)) = -(65 / 384) := by
      rw [curlFst_of_abs_le (by rw [abs_neg, abs_of_pos]; norm_num)]
      norm_num [curlCubic]
    rcases le_abs.1 hs with h | h
    · -- `5 / 16 ≤ s`
      have := strictMonoOn_curlFst_Ici.monotoneOn (a := 5 / 16) (b := s)
        (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) (by linarith)
      linarith
    · -- `s ≤ 3 / 16`
      rcases le_total (-(1 / 4)) s with h' | h'
      · have := strictAntiOn_curlFst_Icc.antitoneOn (a := s) (b := 3 / 16)
          ⟨h', by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
        linarith
      · rcases le_total (-(3 / 8)) s with h'' | h''
        · have := strictMonoOn_curlFst_Iic.monotoneOn (a := -(3 / 8)) (b := s)
            (mem_Iic.2 (by norm_num)) (mem_Iic.2 h') h''
          linarith
        · rcases le_total (-(5 / 8)) s with h3 | h3
          · rw [curlSnd_of_mem_neg h3 (by linarith), le_abs]
            left
            linarith
          · have := strictMonoOn_curlFst_Iic.monotoneOn (a := s) (b := -(5 / 8))
              (mem_Iic.2 (by linarith)) (mem_Iic.2 (by norm_num)) h3
            linarith

/-- The first coordinate and the height of the curl together determine the parameter: the curve
`s ↦ (curlFst s, curlSnd s, curlHeight η s)` is injective. -/
theorem eq_of_curlFst_eq_of_curlHeight_eq {η : ℝ} (hη : η ≠ 0) {s s' : ℝ}
    (h1 : curlFst s = curlFst s') (h2 : curlHeight η s = curlHeight η s') : s = s' := by
  wlog hle : s ≤ s' generalizing s s'
  · exact (this h1.symm h2.symm (le_of_not_ge hle)).symm
  rcases lt_or_ge s (-(1 / 2)) with h | h
  · -- then `s'` lies before `-1 / 2` as well
    have hs : curlFst s < -(1 / 24) := by
      rw [← curlFst_neg_half]
      exact strictMonoOn_curlFst_Iic (mem_Iic.2 (by linarith)) (mem_Iic.2 (by norm_num)) h
    have hs' : s' < -(1 / 2) := by
      by_contra hcon
      have := neg_le_curlFst (not_lt.1 hcon)
      linarith
    exact strictMonoOn_curlFst_Iic.injOn (mem_Iic.2 (by linarith)) (mem_Iic.2 (by linarith)) h1
  · rcases lt_or_ge (1 / 2) s' with h' | h'
    · have hs' : 1 / 24 < curlFst s' := by
        rw [← curlFst_half]
        exact strictMonoOn_curlFst_Ici (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) h'
      have hs : 1 / 2 < s := by
        by_contra hcon
        have := curlFst_le (not_lt.1 hcon)
        linarith
      exact strictMonoOn_curlFst_Ici.injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) h1
    · rw [curlHeight_of_abs_le η (abs_le.2 ⟨by linarith, by linarith⟩),
        curlHeight_of_abs_le η (abs_le.2 ⟨by linarith, by linarith⟩)] at h2
      exact mul_left_cancel₀ (div_ne_zero hη two_ne_zero) h2

/-- **A curl of small heights.**  For every bound `η` of the heights there is a curl of heights
at most `η` whose second coordinate decreases at the first turning point and increases at the
second one, and whose height increases, with positive derivative, between the turning points:
the explicit curl, with the turning points `∓ 1 / 4`. -/
theorem exists_isCurl_valley {η : ℝ} (hη : 0 < η) :
    ∃ (X Y Z : ℝ → ℝ) (sE sW ρ : ℝ), IsCurl X Y Z sE sW ρ ∧ (∀ s, |Z s| ≤ η) ∧
      deriv Y sE < 0 ∧ 0 < deriv Y sW ∧ ∀ s ∈ Icc sE sW, 0 < deriv Z s := by
  refine ⟨curlFst, curlSnd, curlHeight η, -(1 / 4), 1 / 4, 1 / 16, isCurl_curlModel hη,
    abs_curlHeight_le hη.le, ?_, ?_, fun s hs => ?_⟩
  · rw [deriv_curlSnd_of_mem_neg (by norm_num) (by norm_num)]
    norm_num
  · rw [deriv_curlSnd_of_mem_pos (by norm_num) (by norm_num)]
    norm_num
  · rw [deriv_curlHeight_of_abs_lt η (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    positivity

end Skein.KRel
