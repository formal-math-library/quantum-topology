/-
A loop on the circle of radius four through a cusp, and a parameter for the strip.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The profile of a band at a core

For `|s| ≤ 1` the point `D = C + i S` with `C = (1 - s²) ^ n` and `S = s √(∑ (1 - s²) ^ k)`,
`k < 2 n`, runs over the right half of the unit circle from `-i` to `i`, with velocity everywhere
different from zero inside, and `2 C D - 1 = D²` over all of it. So `8 C D` is the circle of radius
`4` round `4` and reaches `0` at the ends with the order `n`, as a smooth arc through the core of a
solid torus of multiplicity `n` does in the base.

## Main definitions

* `Manifold3.SeifertIsotopy.profileCos`, `profileSin`, `profilePoint`, `profileAngle`
* `Manifold3.SeifertIsotopy.stripReparam`: a change of the parameter of the strip.
-/

open Set Function Filter Topology
open scoped ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The cosine `(1 - s²) ^ n` of the profile. -/
def profileCos (n : ℕ) (s : ℝ) : ℝ :=
  (1 - s ^ 2) ^ n

/-- The sine of the profile. -/
def profileSin (n : ℕ) (s : ℝ) : ℝ :=
  s * √(∑ k ∈ Finset.range (2 * n), (1 - s ^ 2) ^ k)

/-- The point of the unit circle of the profile. -/
def profilePoint (n : ℕ) (s : ℝ) : ℂ :=
  (profileCos n s : ℂ) + (profileSin n s : ℂ) * Complex.I

/-- The angle of the profile, written by the cosine so that it is smooth at the ends. -/
def profileAngle (n : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then π / 2 - Real.arcsin (profileCos n s) else Real.arcsin (profileCos n s) - π / 2

variable {n : ℕ} {s : ℝ}

theorem contDiff_profileCos : ContDiff ℝ ∞ (profileCos n) :=
  (contDiff_const.sub (contDiff_id.pow 2)).pow n

theorem continuous_profileSin : Continuous (profileSin n) :=
  continuous_id.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_const.sub (continuous_id.pow 2)).pow _).sqrt

/-- The sum under the root is at least one on `[-1, 1]`. -/
theorem one_le_sum (hn : n ≠ 0) (hs : |s| ≤ 1) :
    1 ≤ ∑ k ∈ Finset.range (2 * n), (1 - s ^ 2) ^ k := by
  have hq : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one s).2 hs)
  have h := Finset.single_le_sum (f := fun k => (1 - s ^ 2) ^ k)
    (fun k _ => pow_nonneg hq k) (Finset.mem_range.2 (show 0 < 2 * n by omega))
  simpa using h

/-- **The profile is on the unit circle.** -/
theorem cos_sq_add_sin_sq (hn : n ≠ 0) (hs : |s| ≤ 1) :
    profileCos n s ^ 2 + profileSin n s ^ 2 = 1 := by
  have h := mul_neg_geom_sum (1 - s ^ 2) (2 * n)
  rw [sub_sub_cancel] at h
  rw [profileSin, mul_pow, Real.sq_sqrt (zero_le_one.trans (one_le_sum hn hs)), profileCos,
    ← pow_mul, mul_comm n 2]
  linarith

theorem norm_profilePoint (hn : n ≠ 0) (hs : |s| ≤ 1) : ‖profilePoint n s‖ = 1 := by
  rw [profilePoint, Complex.norm_add_mul_I, cos_sq_add_sin_sq hn hs, Real.sqrt_one]

theorem profileCos_pos (hs : |s| < 1) : 0 < profileCos n s :=
  pow_pos (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 hs)) n

theorem profileCos_of_abs_eq_one (hn : n ≠ 0) (hs : |s| = 1) : profileCos n s = 0 := by
  rw [profileCos, ← sq_abs, hs]
  simp [hn]

theorem profileSin_one (hn : n ≠ 0) : profileSin n 1 = 1 := by
  simp [profileSin, Finset.sum_range_eq_add_Ico _ (show 0 < 2 * n by omega),
    Finset.sum_eq_zero fun k (hk : k ∈ Finset.Ico 1 (2 * n)) =>
      zero_pow (M₀ := ℝ) (show k ≠ 0 by have := (Finset.mem_Ico.1 hk).1; omega)]

theorem profileSin_neg_one (hn : n ≠ 0) : profileSin n (-1) = -1 := by
  have h := profileSin_one hn
  simp only [profileSin, one_pow, one_mul] at h
  simp only [profileSin, neg_sq, one_pow, h, mul_one]

/-- The ends of the circle of radius four round four. -/
theorem two_mul_cos_mul_point (hn : n ≠ 0) (hs : |s| ≤ 1) :
    2 * (profileCos n s : ℂ) * profilePoint n s - 1 = profilePoint n s ^ 2 := by
  have h := congrArg Complex.ofReal (cos_sq_add_sin_sq hn hs)
  push_cast at h
  rw [profilePoint]
  linear_combination h - (profileSin n s : ℂ) ^ 2 * Complex.I_sq

/-- The profile takes each value once. -/
theorem profilePoint_injective (hn : n ≠ 0) {s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : profilePoint n s = profilePoint n s') : s = s' := by
  have hre : profileCos n s = profileCos n s' := by
    simpa [profilePoint] using congrArg Complex.re h
  have him : profileSin n s = profileSin n s' := by
    simpa [profilePoint] using congrArg Complex.im h
  have hq : ∀ r : ℝ, |r| ≤ 1 → 0 ≤ 1 - r ^ 2 := fun r hr =>
    sub_nonneg.2 ((sq_le_one_iff_abs_le_one r).2 hr)
  have hsq : 1 - s ^ 2 = 1 - s' ^ 2 := (pow_left_inj₀ (hq s hs) (hq s' hs') hn).1 hre
  rw [profileSin, profileSin, hsq] at him
  exact mul_right_cancel₀
    (Real.sqrt_ne_zero'.2 (one_pos.trans_le (one_le_sum hn hs'))) him

/-- The velocity of `C (C + i S)` does not vanish inside. -/
theorem exists_hasDerivAt_cos_mul_point (hn : n ≠ 0) (hs : |s| < 1) :
    ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (fun r => (profileCos n r : ℂ) * profilePoint n r) v s := by
  set G := fun r : ℝ => ∑ k ∈ Finset.range (2 * n), (1 - r ^ 2) ^ k
  have hGd : ContDiff ℝ ∞ G := ContDiff.sum fun k _ =>
    (contDiff_const.sub (contDiff_id.pow 2)).pow k
  have hG0 : G s ≠ 0 := (one_pos.trans_le (one_le_sum hn hs.le)).ne'
  have hc : HasDerivAt (profileCos n) (n * (1 - s ^ 2) ^ (n - 1) * -(2 * s)) s := by
    refine ((((hasDerivAt_pow 2 s).const_sub 1).pow n).congr_deriv ?_ :)
    simp
  have hS : HasDerivAt (profileSin n) (1 * √(G s) + s * (deriv G s / (2 * √(G s)))) s :=
    (hasDerivAt_id s).mul (((hGd.differentiable (by simp) s).hasDerivAt).sqrt hG0)
  refine ⟨_, fun hv => ?_, hc.ofReal_comp.mul (hc.ofReal_comp.add (hS.ofReal_comp.mul_const _))⟩
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp only [profilePoint, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
  have hC : profileCos n s ≠ 0 := (profileCos_pos hs).ne'
  have hpos : (1 - s ^ 2) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 hs)).ne'
  obtain rfl : s = 0 := by
    have h1 : (n * (1 - s ^ 2) ^ (n - 1) * -(2 * s)) * profileCos n s = 0 := by
      nlinarith
    simpa [hn, hpos] using (mul_eq_zero.1 h1).resolve_right hC
  have hG : 0 < G 0 := one_pos.trans_le (one_le_sum hn (by simp))
  simp [profileCos, profileSin, (Real.sqrt_pos.2 hG).ne'] at him

theorem profileAngle_one (hn : n ≠ 0) : profileAngle n 1 = π / 2 := by
  simp [profileAngle, profileCos_of_abs_eq_one hn]

theorem profileAngle_neg_one (hn : n ≠ 0) : profileAngle n (-1) = -(π / 2) := by
  simp [profileAngle, profileCos_of_abs_eq_one hn, show ¬(0 : ℝ) < -1 by norm_num]

/-- The angle is that of the point. -/
theorem exp_profileAngle (hn : n ≠ 0) (hs : |s| ≤ 1) :
    (Circle.exp (profileAngle n s) : ℂ) = profilePoint n s := by
  have hC : profileCos n s ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [cos_sq_add_sin_sq hn hs]
  have hS : √(1 - profileCos n s ^ 2) = |profileSin n s| := by
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith [cos_sq_add_sin_sq hn hs]
  have hsgn : profileSin n s = if 0 < s then |profileSin n s| else -|profileSin n s| := by
    split_ifs with hp
    · exact (abs_of_nonneg (mul_nonneg hp.le (Real.sqrt_nonneg _))).symm
    · rw [abs_of_nonpos (show profileSin n s ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hp) (Real.sqrt_nonneg _)), neg_neg]
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, profilePoint,
    profileAngle, hsgn]
  split_ifs
  · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arcsin hC.1 hC.2,
      Real.cos_arcsin, hS]
  · rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Real.sin_arcsin hC.1 hC.2,
      Real.cos_arcsin, hS]

/-- Near the ends the angle is smooth. -/
theorem contDiffAt_profileAngle (h0 : s ≠ 0) (hC : |profileCos n s| < 1) :
    ContDiffAt ℝ ∞ (profileAngle n) s := by
  have hA : ContDiffAt ℝ ∞ (fun r => Real.arcsin (profileCos n r)) s :=
    (Real.contDiffAt_arcsin (abs_lt.1 hC).1.ne' (abs_lt.1 hC).2.ne).comp s
      contDiff_profileCos.contDiffAt
  rcases h0.lt_or_gt with hneg | hpos
  · refine (hA.sub (contDiffAt_const (c := π / 2))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with r hr
    simp [profileAngle, hr.not_gt]
  · refine ((contDiffAt_const (c := π / 2)).sub hA).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with r hr
    simp [profileAngle, hr]

/-- The change of parameter: it fixes `-1` and `1` and stays near `[-1, 1]`. -/
def stripReparam (x : ℝ) : ℝ :=
  x * √(17 / (1 + 16 * x ^ 2))

theorem contDiff_stripReparam : ContDiff ℝ ∞ stripReparam :=
  contDiff_id.mul ((contDiff_const.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    fun x => by positivity).sqrt fun x => (div_pos (by norm_num) (by positivity)).ne')

theorem stripReparam_one : stripReparam 1 = 1 := by norm_num [stripReparam]

theorem stripReparam_neg_one : stripReparam (-1) = -1 := by norm_num [stripReparam]

theorem sq_stripReparam_sub_one (x : ℝ) :
    stripReparam x ^ 2 - 1 = (x ^ 2 - 1) / (1 + 16 * x ^ 2) := by
  have hd : (1 : ℝ) + 16 * x ^ 2 ≠ 0 := by positivity
  rw [stripReparam, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem abs_stripReparam_lt_one {x : ℝ} (hx : |x| < 1) : |stripReparam x| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one] at hx ⊢
  have := div_neg_of_neg_of_pos (show x ^ 2 - 1 < 0 by linarith)
    (show (0 : ℝ) < 1 + 16 * x ^ 2 by positivity)
  linarith [sq_stripReparam_sub_one x]

/-- Outside the open strip the parameter is near the ends. -/
theorem abs_one_sub_sq_stripReparam_lt {x : ℝ} (hx : 1 ≤ |x|) :
    |1 - stripReparam x ^ 2| < 1 / 8 := by
  rw [abs_sub_comm, sq_stripReparam_sub_one,
    abs_of_nonneg (div_nonneg (sub_nonneg.2 ((one_le_sq_iff_one_le_abs x).2 hx)) (by positivity)),
    div_lt_iff₀ (by positivity)]
  nlinarith

/-- The change of parameter increases. -/
theorem exists_hasDerivAt_stripReparam (x : ℝ) : ∃ d, 0 < d ∧ HasDerivAt stripReparam d x := by
  set d := 1 + 16 * x ^ 2 with hd_def
  have hd : 0 < d := by positivity
  have hq : HasDerivAt (fun r : ℝ => 17 / (1 + 16 * r ^ 2)) (-(17 * (32 * x)) / d ^ 2) x := by
    refine ((((hasDerivAt_pow 2 x).const_mul (16 : ℝ)).const_add 1).inv hd.ne').const_mul (17 : ℝ)
      |>.congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun r => div_eq_mul_inv _ _)
    simp only [hd_def]
    push_cast
    ring
  refine ⟨_, ?_, (hasDerivAt_id x).mul (hq.sqrt (by positivity))⟩
  have hq0 : 0 < 17 / d := by positivity
  have key : 1 * √(17 / d) + id x * (-(17 * (32 * x)) / d ^ 2 / (2 * √(17 / d))) =
      17 / (√(17 / d) * d ^ 2) := by
    have h2 := Real.sq_sqrt hq0.le
    set r := √(17 / d)
    have hr : r ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
    rw [id, one_mul]
    field_simp at h2 ⊢
    nlinarith [hd_def]
  rw [key]
  positivity

theorem strictMono_stripReparam : StrictMono stripReparam := by
  refine strictMono_of_deriv_pos fun x => ?_
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_stripReparam x
  rwa [h.deriv]

end Manifold3.SeifertIsotopy

end
