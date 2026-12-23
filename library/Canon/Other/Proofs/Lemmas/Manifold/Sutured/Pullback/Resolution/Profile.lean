import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profiles of a resolution

On the circle near one the squared distance to one is a function of the imaginary part, and the
imaginary part over it decreases at least like half the inverse. The height is replaced by a
function that is the height up to a small number and at most twice that number.

## Main definitions

* `Canon.Sutured.gaugeOfIm`, `Canon.Sutured.gaugeRatio`: the squared distance and the ratio.
* `Canon.Sutured.heightProfile`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Sutured

/-- The squared distance to one of the point of the right half circle over an imaginary part. -/
def gaugeOfIm (s : ℝ) : ℝ := 2 * (1 - √(1 - s ^ 2))

/-- The imaginary part over the squared distance, for an imaginary part other than zero. -/
def gaugeRatio (s : ℝ) : ℝ := (1 + √(1 - s ^ 2)) / (2 * s)

/-- On the right half circle the squared distance to one is that of the imaginary part. -/
theorem normSq_sub_one_eq_gaugeOfIm {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    Complex.normSq (z - 1) = gaugeOfIm z.im := by
  have e : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  rw [normSq_sub_one_eq hz, gaugeOfIm, show 1 - z.im ^ 2 = z.re ^ 2 by linarith [sq z.im, sq z.re],
    Real.sqrt_sq hre]

variable {s : ℝ}

theorem sqrt_one_sub_sq_mem (hs : |s| ≤ 1 / 2) : √(1 - s ^ 2) ∈ Icc (1 / 2 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_⟩
  rw [Real.sqrt_le_one]
  nlinarith

theorem gaugeRatio_mul_gaugeOfIm (h0 : s ≠ 0) (hs : |s| ≤ 1 / 2) :
    gaugeRatio s * gaugeOfIm s = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hq := Real.sq_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith)
  rw [gaugeRatio, gaugeOfIm]
  field_simp
  linear_combination -hq

theorem gaugeRatio_bounds (h0 : s ≠ 0) (hs : |s| ≤ 1 / 2) :
    1 / (2 * |s|) ≤ |gaugeRatio s| ∧ |gaugeRatio s| ≤ 1 / |s| ∧
      (0 < gaugeRatio s ↔ 0 < s) := by
  obtain ⟨hq, hq1⟩ := sqrt_one_sub_sq_mem hs
  have ha : 0 < |s| := abs_pos.2 h0
  have hn : 0 < 1 + √(1 - s ^ 2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [gaugeRatio, abs_div, abs_of_pos hn, abs_mul, abs_two]
    gcongr
    linarith
  · rw [gaugeRatio, abs_div, abs_of_pos hn, abs_mul, abs_two,
      div_le_div_iff₀ (by positivity) ha]
    nlinarith
  · refine ⟨fun h => ?_, fun h => div_pos hn (by linarith)⟩
    rcases div_pos_iff.1 h with h' | h'
    · linarith [h'.2]
    · linarith [h'.1]

/-- The ratio is odd. -/
theorem abs_gaugeRatio : |gaugeRatio s| = gaugeRatio |s| := by
  rw [gaugeRatio, gaugeRatio, sq_abs, abs_div, abs_mul, abs_two,
    abs_of_pos (show 0 < 1 + √(1 - s ^ 2) by positivity)]

/-- The ratio is least in absolute value at the ends of an interval round zero. -/
theorem gaugeRatio_le_abs (h0 : s ≠ 0) {t : ℝ} (hst : |s| ≤ t) :
    gaugeRatio t ≤ |gaugeRatio s| := by
  have hpos : 0 < |s| := abs_pos.2 h0
  have ht : 0 < t := hpos.trans_le hst
  have hsq : √(1 - t ^ 2) ≤ √(1 - |s| ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [abs_gaugeRatio, gaugeRatio, gaugeRatio]
  gcongr

/-- The ratio falls at least like half the inverse. -/
theorem exists_hasDerivAt_gaugeRatio (h0 : s ≠ 0) (hs : |s| ≤ 1 / 2) :
    ∃ d, HasDerivAt gaugeRatio d s ∧ d ≤ -(1 / (2 * s ^ 2)) := by
  obtain ⟨hq, hq1⟩ := sqrt_one_sub_sq_mem hs
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  set q := √(1 - s ^ 2)
  have hd : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) (-s / q) s := by
    refine (((hasDerivAt_pow 2 s).const_sub 1).sqrt (ne_of_gt (by nlinarith))).congr_deriv ?_
    show -(((2 : ℕ) : ℝ) * s ^ (2 - 1)) / (2 * q) = _
    field_simp
    ring
  refine ⟨_, (hd.const_add 1).div ((hasDerivAt_id' s).const_mul 2) (by simpa using h0), ?_⟩
  simp only [mul_one]
  have hs2 : 0 < s ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  field_simp
  nlinarith

theorem hasDerivAt_gaugeOfIm (hs : |s| ≤ 1 / 2) :
    HasDerivAt gaugeOfIm (2 * s / √(1 - s ^ 2)) s := by
  obtain ⟨hq, -⟩ := sqrt_one_sub_sq_mem hs
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine ((((hasDerivAt_pow 2 s).const_sub 1).sqrt (ne_of_gt (by nlinarith))).const_sub 1
    |>.const_mul 2).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  field_simp
  ring

theorem abs_deriv_gaugeOfIm_le (hs : |s| ≤ 1 / 2) : |2 * s / √(1 - s ^ 2)| ≤ 4 * |s| := by
  obtain ⟨hq, -⟩ := sqrt_one_sub_sq_mem hs
  rw [abs_div, abs_mul, abs_two, abs_of_pos (by linarith : (0 : ℝ) < √(1 - s ^ 2)),
    div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg s]

/-- The height up to `ε`, then rising to `2 ε` and constant. -/
def heightProfile (ε t : ℝ) : ℝ := t + (2 * ε - t) * Real.smoothTransition (t / ε - 1)

variable {ε t : ℝ}

theorem contDiff_heightProfile : ContDiff ℝ ∞ (heightProfile ε) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const ε).sub contDiff_const)))

theorem heightProfile_of_le (hε : 0 < ε) (ht : t ≤ ε) : heightProfile ε t = t := by
  rw [heightProfile, Real.smoothTransition.zero_of_nonpos (by
    linarith [(div_le_one hε).2 ht]), mul_zero, add_zero]

theorem heightProfile_of_ge (hε : 0 < ε) (ht : 2 * ε ≤ t) : heightProfile ε t = 2 * ε := by
  rw [heightProfile, Real.smoothTransition.one_of_one_le (by
    linarith [(le_div_iff₀ hε).2 ht]), mul_one]
  ring

theorem heightProfile_le (hε : 0 < ε) : heightProfile ε t ≤ 2 * ε := by
  rcases le_or_gt (2 * ε) t with h | h
  · rw [heightProfile_of_ge hε h]
  · rw [heightProfile]
    nlinarith [Real.smoothTransition.le_one (t / ε - 1)]

theorem min_le_heightProfile (hε : 0 < ε) : min t ε ≤ heightProfile ε t := by
  rcases le_or_gt t ε with h | h
  · rw [heightProfile_of_le hε h]
    exact min_le_left _ _
  refine (min_le_right _ _).trans ?_
  rcases le_or_gt (2 * ε) t with h' | h'
  · rw [heightProfile_of_ge hε h']
    linarith
  · rw [heightProfile]
    nlinarith [Real.smoothTransition.nonneg (t / ε - 1)]

theorem heightProfile_pos (hε : 0 < ε) (ht : 0 < t) : 0 < heightProfile ε t :=
  (lt_min ht hε).trans_le (min_le_heightProfile hε)

/-- The slopes of the profiles lie between zero and one bound. -/
theorem exists_deriv_heightProfile_mem : ∃ B : ℝ, ∀ {ε : ℝ}, 0 < ε → ∀ t,
    deriv (heightProfile ε) t ∈ Icc 0 B := by
  have hS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hS.continuous_deriv (by simp)).continuousOn
  refine ⟨1 + max B 0, fun {ε} hε t => ?_⟩
  set r := t / ε - 1 with hr
  have hd : deriv (heightProfile ε) t = (1 - Real.smoothTransition r) +
      (2 * ε - t) / ε * deriv Real.smoothTransition r := by
    have h1 : HasDerivAt (fun x => x / ε - 1) (1 / ε) t :=
      ((hasDerivAt_id' t).div_const ε).sub_const 1
    have h2 := ((hS.differentiable (by simp)) r).hasDerivAt.comp t h1
    refine (((hasDerivAt_id' t).add (((hasDerivAt_id' t).const_sub (2 * ε)).mul h2)).congr_deriv
      ?_).deriv
    simp only [Function.comp_apply]
    ring
  have hS0 := Real.smoothTransition.nonneg r
  have hS1 := Real.smoothTransition.le_one r
  have hd0 : 0 ≤ deriv Real.smoothTransition r := Real.smoothTransition.monotone.deriv_nonneg
  rw [hd]
  rcases lt_or_ge r 0 with hr0 | hr0
  · have : deriv Real.smoothTransition r = 0 := by
      rw [(show Real.smoothTransition =ᶠ[nhds r] fun _ => 0 from
        (eventually_lt_nhds hr0).mono fun x hx =>
          Real.smoothTransition.zero_of_nonpos hx.le).deriv_eq, deriv_const]
    rw [this, mul_zero, add_zero]
    exact ⟨by linarith, by linarith [le_max_right B 0]⟩
  rcases lt_or_ge 1 r with hr1 | hr1
  · have : deriv Real.smoothTransition r = 0 := by
      rw [(show Real.smoothTransition =ᶠ[nhds r] fun _ => 1 from
        (eventually_gt_nhds hr1).mono fun x hx =>
          Real.smoothTransition.one_of_one_le hx.le).deriv_eq, deriv_const]
    rw [this, mul_zero, add_zero]
    exact ⟨by linarith, by linarith [le_max_right B 0]⟩
  have hq : (2 * ε - t) / ε = 1 - r := by rw [hr]; field_simp; ring
  have hBr : deriv Real.smoothTransition r ≤ max B 0 :=
    (le_abs_self _).trans ((hB r ⟨hr0, hr1⟩).trans (le_max_left _ _))
  rw [hq]
  constructor <;> nlinarith

end Canon.Sutured

end
