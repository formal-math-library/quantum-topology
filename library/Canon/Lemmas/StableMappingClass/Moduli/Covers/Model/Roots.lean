/-
The explicit inverses of the local models of a branched cover.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The inverses of the local models

The models `z ↦ z²` at a critical point and `u ↦ u + t/u` at a node are inverted away from their
critical values by closed formulas in the parameters, so the inverses are analytic in all
variables at once.

## Main definitions

* `sqrtOne q`: the root of `1 + q` with positive real part, for `‖q‖ < 1`.
* `critRoot c z`: the number `w` near `z` with `w² = z² + c`, for `‖c‖ < ‖z‖²`.
* `neckRoot s t`: the larger root `u` of `u + t/u = s`, for `4‖t‖ < ‖s‖²`.
-/

open Complex Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- The principal square root of `1 + q`. -/
def sqrtOne (q : ℂ) : ℂ :=
  (1 + q) ^ (2⁻¹ : ℂ)

/-- The square of `sqrtOne q` is `1 + q`. -/
theorem sqrtOne_sq (q : ℂ) : sqrtOne q ^ 2 = 1 + q := by
  simp [sqrtOne]

/-- At `0` the root is `1`. -/
@[simp]
theorem sqrtOne_zero : sqrtOne 0 = 1 := by simp [sqrtOne]

/-- For `‖q‖ < 1` the root has positive real part. -/
theorem re_sqrtOne_pos {q : ℂ} (hq : ‖q‖ < 1) : 0 < (sqrtOne q).re := by
  have hs := mem_slitPlane_of_norm_lt_one hq
  have hne : 1 + q ≠ 0 := slitPlane_ne_zero hs
  rw [sqrtOne, cpow_def_of_ne_zero hne, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have him : (log (1 + q) * 2⁻¹).im = arg (1 + q) / 2 := by
    simp [mul_im, log_im, div_eq_mul_inv]
  have h := (mem_slitPlane_iff_arg.1 hs).1
  have h₁ := neg_pi_lt_arg (1 + q)
  have h₂ := (arg_le_pi (1 + q)).lt_of_ne h
  rw [him]
  constructor <;> linarith

/-- A root with positive real part is the principal one. -/
theorem eq_sqrtOne {a q : ℂ} (hq : ‖q‖ < 1) (ha : a ^ 2 = 1 + q) (hre : 0 < a.re) :
    a = sqrtOne q := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ha.trans (sqrtOne_sq q).symm) with h | h
  · exact h
  · have := re_sqrtOne_pos hq
    rw [h, neg_re] at hre
    linarith

/-- The root is analytic. -/
theorem analyticAt_sqrtOne {q : ℂ} (hq : ‖q‖ < 1) : AnalyticAt ℂ sqrtOne q :=
  (analyticAt_const.add analyticAt_id).cpow analyticAt_const (mem_slitPlane_of_norm_lt_one hq)

/-- The number `w` near `z` with `w² = z² + c`. -/
def critRoot (c z : ℂ) : ℂ :=
  z * sqrtOne (c / z ^ 2)

/-- The ratio `c / z²` is small. -/
theorem norm_div_sq_lt_one {c z : ℂ} (h : ‖c‖ < ‖z‖ ^ 2) : ‖c / z ^ 2‖ < 1 := by
  rw [norm_div, norm_pow, div_lt_one ((norm_nonneg c).trans_lt h)]
  exact h

/-- The square of `critRoot c z` is `z² + c`. -/
theorem critRoot_sq {c z : ℂ} (h : ‖c‖ < ‖z‖ ^ 2) : critRoot c z ^ 2 = z ^ 2 + c := by
  have hz : z ≠ 0 := fun hz => by simp [hz] at h; linarith [norm_nonneg c]
  rw [critRoot, mul_pow, sqrtOne_sq, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hz)]

/-- Without perturbation nothing moves. -/
@[simp]
theorem critRoot_zero (z : ℂ) : critRoot 0 z = z := by simp [critRoot]

/-- The inverse of `z ↦ critRoot c z` is `w ↦ critRoot (-c) w`. -/
theorem critRoot_critRoot {c z : ℂ} (h : ‖c‖ < ‖z‖ ^ 2) (h' : ‖c‖ < ‖z ^ 2 + c‖) :
    critRoot (-c) (critRoot c z) = z := by
  have hz : z ≠ 0 := fun hz => by simp [hz] at h; linarith [norm_nonneg c]
  have hsq := critRoot_sq h
  have hw : critRoot c z ≠ 0 := fun hw => by
    rw [hw] at hsq
    rw [← hsq] at h'
    simp at h'
    linarith [norm_nonneg c]
  have hq := norm_div_sq_lt_one h
  have hq' : ‖-c / critRoot c z ^ 2‖ < 1 := by
    rw [hsq, norm_div, norm_neg, div_lt_one ((norm_nonneg c).trans_lt h')]
    exact h'
  set a := sqrtOne (c / z ^ 2) with ha
  have ha' : 0 < a.re := re_sqrtOne_pos hq
  have hinv : a⁻¹ = sqrtOne (-c / critRoot c z ^ 2) := by
    refine eq_sqrtOne hq' ?_ ?_
    · rw [inv_pow, sqrtOne_sq, hsq]
      have h0 : z ^ 2 + c ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hw
      field_simp
      ring
    · rw [inv_re]
      exact div_pos ha' (normSq_pos.2 fun h0 => by rw [h0] at ha'; simp at ha')
  change critRoot c z * sqrtOne (-c / critRoot c z ^ 2) = z
  rw [← hinv, critRoot, ← ha, mul_assoc, mul_inv_cancel₀ (fun h0 => by rw [h0] at ha'; simp at ha'),
    mul_one]

/-- `critRoot` is analytic in both variables. -/
theorem analyticAt_critRoot {c z : ℂ} (h : ‖c‖ < ‖z‖ ^ 2) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => critRoot p.1 p.2) (c, z) := by
  have hz : z ^ 2 ≠ 0 := fun hz => by simp_all; linarith [norm_nonneg c]
  exact analyticAt_snd.mul ((analyticAt_sqrtOne (norm_div_sq_lt_one h)).comp
    (f := fun p : ℂ × ℂ => p.1 / p.2 ^ 2) (x := (c, z))
    (analyticAt_fst.div (analyticAt_snd.pow 2) hz))

/-- The larger root of `u + t / u = s`. -/
def neckRoot (s t : ℂ) : ℂ :=
  s * (1 + sqrtOne (-(4 * t / s ^ 2))) / 2

/-- Without smoothing the root is `s`. -/
@[simp]
theorem neckRoot_zero (s : ℂ) : neckRoot s 0 = s := by
  simp [neckRoot]
  ring

variable {s t : ℂ}

/-- The ratio `4t / s²` is small. -/
theorem norm_neck_ratio_lt_one (h : 4 * ‖t‖ < ‖s‖ ^ 2) : ‖-(4 * t / s ^ 2)‖ < 1 := by
  rw [norm_neg]
  exact norm_div_sq_lt_one (by simpa using h)

/-- The larger root solves `u² + t = s u`. -/
theorem neckRoot_quadratic (h : 4 * ‖t‖ < ‖s‖ ^ 2) :
    neckRoot s t ^ 2 + t = s * neckRoot s t := by
  have hs : s ≠ 0 := fun hs => by simp [hs] at h; linarith [norm_nonneg t]
  have ha := sqrtOne_sq (-(4 * t / s ^ 2))
  have ha' : s ^ 2 * sqrtOne (-(4 * t / s ^ 2)) ^ 2 = s ^ 2 - 4 * t := by
    rw [ha, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ (pow_ne_zero 2 hs)]
    ring
  rw [neckRoot]
  linear_combination ha' / 4

/-- The larger root is not zero. -/
theorem neckRoot_ne_zero (h : 4 * ‖t‖ < ‖s‖ ^ 2) : neckRoot s t ≠ 0 := by
  have hs : s ≠ 0 := fun hs => by simp [hs] at h; linarith [norm_nonneg t]
  have ha := re_sqrtOne_pos (norm_neck_ratio_lt_one h)
  refine div_ne_zero (mul_ne_zero hs fun h0 => ?_) two_ne_zero
  have := congrArg Complex.re h0
  simp only [add_re, one_re, zero_re] at this
  linarith

/-- The larger root solves `u + t / u = s`. -/
theorem neckRoot_add_div (h : 4 * ‖t‖ < ‖s‖ ^ 2) : neckRoot s t + t / neckRoot s t = s := by
  have := neckRoot_quadratic h
  have h0 := neckRoot_ne_zero h
  field_simp
  linear_combination this

/-- The larger root has `|u|² > |t|`. -/
theorem norm_lt_norm_neckRoot_sq (h : 4 * ‖t‖ < ‖s‖ ^ 2) : ‖t‖ < ‖neckRoot s t‖ ^ 2 := by
  have hs : 0 < ‖s‖ := by
    by_contra h0
    have : ‖s‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this] at h
    linarith [norm_nonneg t]
  set a := sqrtOne (-(4 * t / s ^ 2)) with hadef
  have ha : 0 < a.re := re_sqrtOne_pos (norm_neck_ratio_lt_one h)
  have ht : t = neckRoot s t * (s * (1 - a) / 2) := by
    have := neckRoot_quadratic h
    have e : neckRoot s t = s * (1 + a) / 2 := rfl
    rw [e] at this ⊢
    linear_combination this
  have hlt : ‖1 - a‖ < ‖1 + a‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp
    nlinarith
  have hr : 0 < ‖neckRoot s t‖ := norm_pos_iff.2 (neckRoot_ne_zero h)
  calc ‖t‖ = ‖neckRoot s t‖ * (‖s‖ * ‖1 - a‖ / 2) := by
        conv_lhs => rw [ht]
        simp
    _ < ‖neckRoot s t‖ * (‖s‖ * ‖1 + a‖ / 2) := by gcongr
    _ = ‖neckRoot s t‖ ^ 2 := by
        have e : neckRoot s t = s * (1 + a) / 2 := rfl
        rw [sq, e]
        simp

/-- A point with `|t| < |u|²` is the larger root of its value. -/
theorem neckRoot_eq {u : ℂ} (hu : ‖t‖ < ‖u‖ ^ 2) (h : 4 * ‖t‖ < ‖u + t / u‖ ^ 2) :
    neckRoot (u + t / u) t = u := by
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu; linarith [norm_nonneg t]
  set r := neckRoot (u + t / u) t with hr
  have hr0 : r ≠ 0 := neckRoot_ne_zero h
  have he : (r - u) * (u * r - t) = 0 := by
    have := neckRoot_add_div h
    rw [← hr] at this
    field_simp at this
    linear_combination this
  rcases mul_eq_zero.1 he with h₁ | h₁
  · exact sub_eq_zero.1 h₁
  · exfalso
    have hlt := norm_lt_norm_neckRoot_sq h
    rw [← hr] at hlt
    have hn : ‖u‖ * ‖r‖ = ‖t‖ := by rw [← norm_mul, sub_eq_zero.1 h₁]
    nlinarith [mul_lt_mul'' hu hlt (norm_nonneg _) (norm_nonneg _)]

/-- A point with `|u|² < |t|` is the smaller root of its value. -/
theorem div_neckRoot_eq {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ ^ 2 < ‖t‖)
    (h : 4 * ‖t‖ < ‖u + t / u‖ ^ 2) : t / neckRoot (u + t / u) t = u := by
  have ht : t ≠ 0 := fun h0 => by simp [h0] at hu; nlinarith [norm_nonneg u]
  have hv : ‖t‖ < ‖t / u‖ ^ 2 := by
    rw [norm_div, div_pow, lt_div_iff₀ (by positivity)]
    nlinarith [norm_pos_iff.2 ht]
  have e : t / (t / u) = u := by field_simp
  have e' : t / u + t / (t / u) = u + t / u := by rw [e, add_comm]
  have := neckRoot_eq hv (by rw [e']; exact h)
  rw [e'] at this
  rw [this, e]

/-- Off the critical values no point has `|u|² = |t|`. -/
theorem norm_sq_ne_of_lt {u : ℂ} (h : 4 * ‖t‖ < ‖u + t / u‖ ^ 2) : ‖u‖ ^ 2 ≠ ‖t‖ := by
  intro he
  have h1 : ‖t / u‖ ≤ ‖u‖ := by
    rcases eq_or_ne u 0 with h0 | h0
    · simp [h0]
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0), ← he, sq]
  nlinarith [norm_add_le u (t / u), norm_nonneg (u + t / u)]

/-- `neckRoot` is analytic in both variables. -/
theorem analyticAt_neckRoot (h : 4 * ‖t‖ < ‖s‖ ^ 2) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => neckRoot p.1 p.2) (s, t) := by
  have hs : s ^ 2 ≠ 0 := fun hs => by simp_all; linarith [norm_nonneg t]
  exact (analyticAt_fst.mul (analyticAt_const.add ((analyticAt_sqrtOne
    (norm_neck_ratio_lt_one h)).comp (f := fun p : ℂ × ℂ => -(4 * p.2 / p.1 ^ 2)) (x := (s, t))
      ((analyticAt_const.mul analyticAt_snd).div (analyticAt_fst.pow 2) hs).neg))).div_const

end StableMappingClass.Moduli
