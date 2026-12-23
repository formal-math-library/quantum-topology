import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A twisted band between two walls

The model of Seifert's band at a crossing. In coordinates `(p, q, z)` the two branches of the
crossing lie over the lines `p = q` (upper) and `p = -q` (lower), and the oriented smoothing is the
pair of curves `p = ± width q`. Above `z = 0` the model is the pair of walls over these curves;
below it is the part `|q| ≤ |p|` of the zero set of `bandEqn`. This equation is affine in
`bend z`, so that each edge lies exactly over its line, at the height `edgeHeight (± 1)`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real

namespace Canon.SeifertBand

/-- The amount by which the squared width of the smoothing exceeds that of the crossing. -/
def gap (q : ℝ) : ℝ := expNegInvGlue (expNegInvGlue (1 - q ^ 2))

/-- Half the width of the smoothed crossing at `q`: the curves of the smoothing are
`p = ± width q`. -/
def width (q : ℝ) : ℝ := √(q ^ 2 + gap q)

/-- The bend of the surface at the height `z`: positive below `0`, zero from there on. -/
def bend (z : ℝ) : ℝ := expNegInvGlue (-z)

/-- The equation of the band and of the walls above it. -/
def bandEqn (p q z : ℝ) : ℝ := p * (p ^ 2 - q ^ 2 - gap q) + bend z * (p + q / 2)

/-- The height of the edge over the line `p = s q`, for `s = 1` or `s = -1`. -/
def edgeHeight (s q : ℝ) : ℝ :=
  -(expNegInvGlue (1 - q ^ 2) / (1 + expNegInvGlue (1 - q ^ 2) * log (1 + s / 2)))

/-- The ratio `q / p` of a point of the band, read off from `p`, `q` and the height. -/
def slope (p q z : ℝ) : ℝ := 2 * (q ^ 2 + gap q - p ^ 2 - bend z) / bend z

/-! ### The profile functions -/

lemma expNegInvGlue_le_exp_neg_one {x : ℝ} (hx : x ≤ 1) : expNegInvGlue x ≤ exp (-1) := by
  refine (expNegInvGlue.monotone hx).trans ?_
  norm_num [expNegInvGlue]

lemma exp_neg_one_lt_half : exp (-1) < 1 / 2 := by
  rw [exp_neg, one_div]
  exact inv_strictAnti₀ two_pos (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

lemma gap_nonneg (q : ℝ) : 0 ≤ gap q := expNegInvGlue.nonneg _

lemma profile_lt_half (q : ℝ) : expNegInvGlue (1 - q ^ 2) < 1 / 2 :=
  (expNegInvGlue_le_exp_neg_one (by nlinarith [sq_nonneg q])).trans_lt exp_neg_one_lt_half

lemma gap_lt_half (q : ℝ) : gap q < 1 / 2 :=
  (expNegInvGlue_le_exp_neg_one (by linarith [profile_lt_half q])).trans_lt exp_neg_one_lt_half

lemma gap_pos {q : ℝ} (hq : q ^ 2 < 1) : 0 < gap q :=
  expNegInvGlue.pos_of_pos (expNegInvGlue.pos_of_pos (by linarith))

lemma gap_eq_zero {q : ℝ} (hq : 1 ≤ q ^ 2) : gap q = 0 := by
  rw [gap, expNegInvGlue.zero_of_nonpos (x := 1 - q ^ 2) (by linarith), expNegInvGlue.zero]

lemma gap_neg (q : ℝ) : gap (-q) = gap q := by simp [gap]

lemma gap_antitone {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : gap b ≤ gap a :=
  expNegInvGlue.monotone (expNegInvGlue.monotone (by linarith))

lemma sq_add_gap_pos (q : ℝ) : 0 < q ^ 2 + gap q := by
  rcases lt_or_ge (q ^ 2) 1 with h | h
  · nlinarith [gap_pos h, sq_nonneg q]
  · linarith [gap_nonneg q]

lemma sq_width (q : ℝ) : width q ^ 2 = q ^ 2 + gap q := sq_sqrt (sq_add_gap_pos q).le

lemma width_pos (q : ℝ) : 0 < width q := sqrt_pos.2 (sq_add_gap_pos q)

lemma width_eq_abs {q : ℝ} (hq : 1 ≤ q ^ 2) : width q = |q| := by
  rw [width, gap_eq_zero hq, add_zero, sqrt_sq_eq_abs]

lemma abs_le_width (q : ℝ) : |q| ≤ width q := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by linarith [gap_nonneg q])

lemma abs_lt_width {q : ℝ} (hq : q ^ 2 < 1) : |q| < width q := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_lt_sqrt (sq_nonneg q) (by linarith [gap_pos hq])

lemma contDiff_gap : ContDiff ℝ ∞ gap :=
  expNegInvGlue.contDiff.comp (expNegInvGlue.contDiff.comp (by fun_prop))

lemma contDiff_width : ContDiff ℝ ∞ width :=
  contDiff_iff_contDiffAt.2 fun q =>
    (contDiffAt_sqrt (sq_add_gap_pos q).ne').comp q
      (((contDiff_id.pow 2).add contDiff_gap).contDiffAt)

lemma contDiff_bend : ContDiff ℝ ∞ bend := expNegInvGlue.contDiff.comp contDiff_neg

lemma bend_pos {z : ℝ} (hz : z < 0) : 0 < bend z := expNegInvGlue.pos_of_pos (by linarith)

lemma bend_eq_zero {z : ℝ} (hz : 0 ≤ z) : bend z = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

lemma bend_eq_exp {z : ℝ} (hz : z < 0) : bend z = exp z⁻¹ := by
  simp [bend, expNegInvGlue, hz.not_ge, inv_neg]

lemma bend_le_bend {a b : ℝ} (ha : a < 0) : bend a ≤ bend b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra! hab
    rcases lt_or_ge b 0 with hb | hb
    · rw [bend_eq_exp ha, bend_eq_exp hb, exp_le_exp] at h
      exact absurd ((inv_le_inv_of_neg ha hb).1 h) hab.not_ge
    · exact absurd h (by simpa [bend_eq_zero hb] using bend_pos ha)
  · exact fun h => expNegInvGlue.monotone (neg_le_neg h)

lemma hasDerivAt_bend {z : ℝ} (hz : z < 0) : HasDerivAt bend (-(bend z / z ^ 2)) z := by
  have h : HasDerivAt (fun y => exp y⁻¹) (exp z⁻¹ * -(z ^ 2)⁻¹) z :=
    (hasDerivAt_inv hz.ne).exp
  refine (h.congr_deriv (by rw [bend_eq_exp hz]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hz] with y hy using bend_eq_exp hy

lemma deriv_bend_neg {z : ℝ} (hz : z < 0) : deriv bend z < 0 := by
  rw [(hasDerivAt_bend hz).deriv, neg_lt_zero]
  exact div_pos (bend_pos hz) (sq_pos_of_neg hz)

/-- The inverse of `bend`, with the value `0` at `0`. -/
lemma bend_inv_log {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) : bend (log x)⁻¹ = x := by
  rcases h₀.eq_or_lt with rfl | h
  · simp [bend]
  · rw [bend_eq_exp (inv_lt_zero.2 (log_neg h h₁)), inv_inv, exp_log h]

lemma inv_log_bend {z : ℝ} (hz : z ≤ 0) : (log (bend z))⁻¹ = z := by
  rcases hz.eq_or_lt with rfl | h
  · simp [bend]
  · rw [bend_eq_exp h, log_exp, inv_inv]

/-! ### The edges -/

lemma edgeHeight_denom_pos {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) :
    0 < 1 + expNegInvGlue (1 - q ^ 2) * log (1 + s / 2) := by
  have h₀ := expNegInvGlue.nonneg (1 - q ^ 2)
  have h₁ := profile_lt_half q
  have hl : -1 ≤ log (1 + s / 2) := by
    rw [le_log_iff_exp_le (by rcases hs with rfl | rfl <;> norm_num)]
    rcases hs with rfl | rfl <;> linarith [exp_neg_one_lt_half]
  nlinarith

lemma contDiff_edgeHeight {s : ℝ} (hs : s = 1 ∨ s = -1) : ContDiff ℝ ∞ (edgeHeight s) :=
  (ContDiff.div (expNegInvGlue.contDiff.comp (by fun_prop))
    (contDiff_const.add ((expNegInvGlue.contDiff.comp (by fun_prop)).mul contDiff_const))
    fun q => (edgeHeight_denom_pos hs q).ne').neg

lemma edgeHeight_eq_zero (s : ℝ) {q : ℝ} (hq : 1 ≤ q ^ 2) : edgeHeight s q = 0 := by
  simp [edgeHeight, expNegInvGlue.zero_of_nonpos (x := 1 - q ^ 2) (by linarith)]

lemma edgeHeight_neg {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ} (hq : q ^ 2 < 1) :
    edgeHeight s q < 0 :=
  neg_lt_zero.2 (div_pos (expNegInvGlue.pos_of_pos (by linarith)) (edgeHeight_denom_pos hs q))

lemma edgeHeight_nonpos {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) : edgeHeight s q ≤ 0 :=
  neg_nonpos.2 (div_nonneg (expNegInvGlue.nonneg _) (edgeHeight_denom_pos hs q).le)

/-- The upper edge is the higher one. -/
lemma edgeHeight_neg_one_lt {q : ℝ} (hq : q ^ 2 < 1) : edgeHeight (-1) q < edgeHeight 1 q := by
  have hw : 0 < expNegInvGlue (1 - q ^ 2) := expNegInvGlue.pos_of_pos (by linarith)
  refine neg_lt_neg (div_lt_div_of_pos_left hw (edgeHeight_denom_pos (Or.inr rfl) q) ?_)
  have : log (1 + (-1 : ℝ) / 2) < log (1 + 1 / 2) := log_lt_log (by norm_num) (by norm_num)
  nlinarith

/-- At the height of an edge the bend is the gap divided by `1 + s / 2`. -/
lemma bend_edgeHeight {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) :
    bend (edgeHeight s q) = gap q / (1 + s / 2) := by
  rcases lt_or_ge (q ^ 2) 1 with hq | hq
  · have hw : 0 < expNegInvGlue (1 - q ^ 2) := expNegInvGlue.pos_of_pos (by linarith)
    have hk : 0 < 1 + s / 2 := by rcases hs with rfl | rfl <;> norm_num
    have hd := edgeHeight_denom_pos hs q
    rw [bend_eq_exp (edgeHeight_neg hs hq), gap]
    have hg : expNegInvGlue (expNegInvGlue (1 - q ^ 2)) =
        exp (-(expNegInvGlue (1 - q ^ 2))⁻¹) := by
      simp [expNegInvGlue, (show 0 < 1 - q ^ 2 by linarith).not_ge,
        (exp_pos _).not_ge]
    rw [hg, div_eq_mul_inv, ← exp_log (inv_pos.2 hk), ← exp_add, log_inv, edgeHeight]
    congr 1
    field_simp
    ring
  · simp [edgeHeight_eq_zero s hq, gap_eq_zero hq, bend]

/-- The edge over `p = s q` lies on the band. -/
lemma bandEqn_edge {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℝ) :
    bandEqn (s * q) q (edgeHeight s q) = 0 := by
  rw [bandEqn, bend_edgeHeight hs]
  rcases hs with rfl | rfl <;> ring

lemma slope_edge {s : ℝ} (hs : s = 1 ∨ s = -1) {q : ℝ} (hq : q ^ 2 < 1) :
    slope (s * q) q (edgeHeight s q) = s := by
  have hg := gap_pos hq
  rw [slope, bend_edgeHeight hs]
  rcases hs with rfl | rfl <;> field_simp <;> ring

/-- The walls: where the bend vanishes the equation has the roots `0` and `± width q`. -/
lemma bandEqn_eq_zero_iff_of_nonneg {p q z : ℝ} (hz : 0 ≤ z) :
    bandEqn p q z = 0 ↔ p = 0 ∨ |p| = width q := by
  rw [bandEqn, bend_eq_zero hz, zero_mul, add_zero, mul_eq_zero, ← sq_abs p]
  refine or_congr_right ?_
  rw [sub_sub, sub_eq_zero, ← sq_width, sq_eq_sq₀ (abs_nonneg p) (width_pos q).le]

/-- On the band the slope is the ratio `q / p`. -/
lemma eq_slope_mul {p q z : ℝ} (hz : z < 0) (h : bandEqn p q z = 0) :
    q = slope p q z * p := by
  have := bend_pos hz
  rw [slope]
  field_simp
  unfold bandEqn at h
  linear_combination 2 * h

/-- `slope_side_iff` for positive `p` and `r = s q`, in terms of the gap and the bend. -/
lemma side_iff_of_pos {s p r g ζ : ℝ} (hs : s = 1 ∨ s = -1) (hp : 1 / 2 ≤ p) (hr : 1 / 2 ≤ r)
    (hg₀ : 0 ≤ g) (hg : g < 1 / 2) (hζ : 0 < ζ)
    (h : p * (p ^ 2 - r ^ 2 - g) + ζ * (p + s * r / 2) = 0) :
    r ≤ p ↔ ζ * (1 + s / 2) ≤ g := by
  have hl : 0 < p + s * r / 2 := by
    by_contra! hl
    have h₁ : 0 ≤ p ^ 2 - r ^ 2 - g := by
      by_contra! h₂
      nlinarith
    have h₃ : r ≤ p := by nlinarith
    rcases hs with rfl | rfl <;> linarith
  have hB : s / 2 * g - (1 + s / 2) * p * (p + r) < 0 := by
    rcases hs with rfl | rfl <;> nlinarith
  have key : (ζ * (1 + s / 2) - g) * (p + s * r / 2) =
      (p - r) * (s / 2 * g - (1 + s / 2) * p * (p + r)) := by
    rcases hs with rfl | rfl
    · linear_combination (3 / 2) * h
    · linear_combination (1 / 2) * h
  constructor
  · intro hrp
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.2 hlt) hl]
  · intro hle
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (neg_pos.2 hB)]

/-- Near an end of an edge, on the side of `p = s q`, the band lies inside the edge exactly
where it lies above it. -/
lemma slope_side_iff {s p q z : ℝ} (hs : s = 1 ∨ s = -1) (hz : z < 0) (hp : 1 / 2 ≤ |p|)
    (hq : 1 / 2 ≤ |q|) (hpq : 0 < p * (s * q)) (h : bandEqn p q z = 0) :
    |q| ≤ |p| ↔ edgeHeight s q ≤ z := by
  have hk : 0 < 1 + s / 2 := by rcases hs with rfl | rfl <;> norm_num
  rw [← bend_le_bend hz, bend_edgeHeight hs, le_div_iff₀ hk]
  have hq' : q = s * (s * q) := by rcases hs with rfl | rfl <;> ring
  have hr2 : |q| = |s * q| := by rcases hs with rfl | rfl <;> simp
  rw [hr2] at hq ⊢
  unfold bandEqn at h
  have h2 : (s * q) ^ 2 = q ^ 2 := by rcases hs with rfl | rfl <;> ring
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpq with ⟨hp₀, hr₀⟩ | ⟨hp₀, hr₀⟩
  · rw [abs_of_pos hp₀] at hp ⊢
    rw [abs_of_pos hr₀] at hq ⊢
    refine side_iff_of_pos hs hp hq (gap_nonneg q) (gap_lt_half q) (bend_pos hz) ?_
    rw [h2, ← hq']
    exact h
  · rw [abs_of_neg hp₀] at hp ⊢
    rw [abs_of_neg hr₀] at hq ⊢
    refine side_iff_of_pos hs hp hq (gap_nonneg q) (gap_lt_half q) (bend_pos hz) ?_
    rw [neg_sq, neg_sq, h2, mul_neg, ← hq']
    linear_combination -h

end Canon.SeifertBand
