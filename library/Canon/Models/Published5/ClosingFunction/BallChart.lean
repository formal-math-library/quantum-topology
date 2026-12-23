/-
A diffeomorphism of the ball, with an open solid torus of its boundary, onto a product of discs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The ball as a product of discs

The open unit ball of `ℂ²` together with the open solid torus `|w| < |z|` of the unit sphere is
mapped diffeomorphically onto the pairs `(u, v)` with `|u| ≤ 1` and `|v|² < 3 + |u|²`; the solid
torus goes to `|u| = 1`.

* `Published5.BallChart.toDiscs`, `Published5.BallChart.ofDiscs`: the map and its inverse.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Published5.BallChart

/-! ### The moduli -/

/-- The discriminant of the equation `(1 - Q) κ² - (2 - P - Q) κ + Q = 0`. -/
def disc (P Q : ℝ) : ℝ := (2 - P - Q) ^ 2 - 4 * Q * (1 - Q)

/-- The quotient `κ / Q` for the smaller solution `κ` of the equation. -/
def spread (P Q : ℝ) : ℝ := 2 / (2 - P - Q + √(disc P Q))

/-- The quotient `Q / κ` in terms of `κ` and `U = P / (1 - Q)`. -/
def gather (U κ : ℝ) : ℝ := (2 - U - κ) / (1 + (1 - U) * κ - κ ^ 2)

/-- The squared moduli of the points of the open ball and of the open solid torus. -/
def IsInner (P Q : ℝ) : Prop := 0 ≤ P ∧ 0 ≤ Q ∧ P + Q ≤ 1 ∧ (P + Q < 1 ∨ Q < P)

variable {P Q U κ : ℝ}

theorem IsInner.lt_one (h : IsInner P Q) : Q < 1 := by
  obtain ⟨h1, h2, h3, h4 | h4⟩ := h <;> linarith

theorem IsInner.disc_pos (h : IsInner P Q) : 0 < disc P Q := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold disc
  rcases h4 with h4 | h4
  · nlinarith [sq_nonneg (2 * Q - 1)]
  · nlinarith [sq_nonneg (P - Q), mul_nonneg h1 (sub_nonneg.2 h3)]

theorem IsInner.denom_pos (h : IsInner P Q) : 0 < 2 - P - Q + √(disc P Q) := by
  have := Real.sqrt_nonneg (disc P Q)
  have := h.2.2.1
  linarith

/-- The smaller solution is less than one. -/
theorem IsInner.mul_spread_lt_one (h : IsInner P Q) : Q * spread P Q < 1 := by
  have h0 := h.denom_pos
  have hd := h.disc_pos
  have hs := Real.sqrt_pos.2 hd
  have hs2 := Real.sq_sqrt hd.le
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [spread, mul_div_assoc', div_lt_one h0]
  by_contra! hc
  have h5 : √(disc P Q) ≤ Q * 2 - (2 - P - Q) := by linarith
  have h6 : √(disc P Q) ^ 2 ≤ (Q * 2 - (2 - P - Q)) ^ 2 := pow_le_pow_left₀ hs.le h5 2
  rw [hs2, disc] at h6
  rcases h4 with h4 | h4 <;> nlinarith

/-- The equation of the smaller solution, divided by `Q`. -/
theorem spread_eq (h0 : 0 ≤ disc P Q) (h1 : 2 - P - Q + √(disc P Q) ≠ 0) :
    (1 - Q) * Q * spread P Q ^ 2 - (2 - P - Q) * spread P Q + 1 = 0 := by
  have h2 := Real.sq_sqrt h0
  rw [spread]
  field_simp
  rw [disc] at h2 ⊢
  linear_combination h2

/-- The modulus `Q` in terms of the smaller solution. -/
theorem spread_mul (h0 : 0 ≤ disc P Q) (h1 : 2 - P - Q + √(disc P Q) ≠ 0) (hQ : 1 - Q ≠ 0) :
    spread P Q * (2 - P / (1 - Q) - Q * spread P Q) =
      1 + (1 - P / (1 - Q)) * (Q * spread P Q) - (Q * spread P Q) ^ 2 := by
  have h := spread_eq h0 h1
  field_simp
  linear_combination (-(1 - Q)) * h

/-- The quotient at the points of the solid torus. -/
theorem spread_one_sub (h : Q ≤ 1 / 2) : spread (1 - Q) Q = (1 - Q)⁻¹ := by
  have h1 : disc (1 - Q) Q = (1 - 2 * Q) ^ 2 := by
    rw [disc]
    ring
  rw [spread, h1, Real.sqrt_sq (by linarith),
    show 2 - (1 - Q) - Q + (1 - 2 * Q) = 2 * (1 - Q) by ring, div_mul_cancel_left₀ two_ne_zero]

/-- The squared moduli of the images. -/
def IsOuter (U κ : ℝ) : Prop := 0 ≤ U ∧ U ≤ 1 ∧ 0 ≤ κ ∧ κ < 1

theorem IsOuter.denom_pos (h : IsOuter U κ) : 0 < 1 + (1 - U) * κ - κ ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  nlinarith [mul_nonneg (sub_nonneg.2 h2) h3]

theorem IsOuter.gather_pos (h : IsOuter U κ) : 0 < gather U κ :=
  div_pos (by linarith [h.2.1, h.2.2.2]) h.denom_pos

theorem IsOuter.one_sub (h : IsOuter U κ) :
    1 - κ * gather U κ = (1 - κ) / (1 + (1 - U) * κ - κ ^ 2) := by
  rw [gather, mul_div_assoc', one_sub_div h.denom_pos.ne']
  congr 1
  ring

theorem IsOuter.one_sub_pos (h : IsOuter U κ) : 0 < 1 - κ * gather U κ := by
  rw [h.one_sub]
  exact div_pos (by linarith [h.2.2.2]) h.denom_pos

/-- The moduli of the point of the ball with given image. -/
theorem IsOuter.isInner (h : IsOuter U κ) :
    IsInner ((1 - κ * gather U κ) * U) (κ * gather U κ) := by
  have h1 := h.one_sub_pos
  refine ⟨mul_nonneg h1.le h.1, mul_nonneg h.2.2.1 h.gather_pos.le, by nlinarith [h.2.1], ?_⟩
  rcases h.2.1.lt_or_eq with hU | hU
  · exact Or.inl (by nlinarith)
  · right
    have h2 := h.denom_pos
    have h3 : 1 / 2 < 1 - κ * gather U κ := by
      rw [h.one_sub, lt_div_iff₀ h2, hU]
      nlinarith [h.2.2.2]
    rw [hU] at h3 ⊢
    linarith

/-- The smaller solution for the point of the ball with given image. -/
theorem IsOuter.spread_eq (h : IsOuter U κ) :
    spread ((1 - κ * gather U κ) * U) (κ * gather U κ) = (gather U κ)⁻¹ := by
  have hd := h.denom_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - κ * gather U κ := ⟨_, rfl⟩
  have htd : t * (1 + (1 - U) * κ - κ ^ 2) = 1 - κ := by
    rw [ht, h.one_sub, div_mul_cancel₀ _ hd.ne']
  have hn : gather U κ = 1 + t * (1 - U - κ) := by
    rw [gather, div_eq_iff hd.ne']
    linear_combination -(1 - U - κ) * htd
  have hQ : κ * gather U κ = 1 - t := by rw [ht]; ring
  have hpos : 0 ≤ 1 + t * (1 - U) - 2 * t * κ := by
    have h1 : 0 ≤ (1 + t * (1 - U) - 2 * t * κ) * (1 + (1 - U) * κ - κ ^ 2) := by
      have : (1 + t * (1 - U) - 2 * t * κ) * (1 + (1 - U) * κ - κ ^ 2) =
          (1 - κ) ^ 2 + (1 - U) := by
        linear_combination (1 - U - 2 * κ) * htd
      rw [this]
      nlinarith [sq_nonneg (1 - κ), h.2.1]
    exact nonneg_of_mul_nonneg_left h1 hd
  have hs : √(disc (t * U) (1 - t)) = 1 + t * (1 - U) - 2 * t * κ := by
    have : disc (t * U) (1 - t) = (1 + t * (1 - U) - 2 * t * κ) ^ 2 := by
      rw [disc]
      linear_combination (4 * t) * htd
    rw [this, Real.sqrt_sq hpos]
  have hn0 := h.gather_pos.ne'
  rw [hQ, show 1 - (1 - t) = t by ring, spread, hs, hn]
  rw [hn] at hn0
  rw [show 2 - t * U - (1 - t) + (1 + t * (1 - U) - 2 * t * κ) = 2 * (1 + t * (1 - U - κ)) by ring,
    div_mul_cancel_left₀ two_ne_zero]

/-! ### The maps -/

/-- The factor by which the first coordinate is stretched. -/
def stretchFst (q : ℂ × ℂ) : ℝ := (√(1 - ‖q.2‖ ^ 2))⁻¹

/-- The factor by which the second coordinate is stretched. -/
def stretchSnd (q : ℂ × ℂ) : ℝ :=
  √((3 + ‖q.1‖ ^ 2 / (1 - ‖q.2‖ ^ 2)) * spread (‖q.1‖ ^ 2) (‖q.2‖ ^ 2))

/-- The map of the ball onto the product of discs. -/
def toDiscs (q : ℂ × ℂ) : ℂ × ℂ := (stretchFst q • q.1, stretchSnd q • q.2)

/-- The normalised squared modulus of the second coordinate. -/
def ratio (r : ℂ × ℂ) : ℝ := ‖r.2‖ ^ 2 / (3 + ‖r.1‖ ^ 2)

/-- The inverse map. -/
def ofDiscs (r : ℂ × ℂ) : ℂ × ℂ :=
  (√(1 - ratio r * gather (‖r.1‖ ^ 2) (ratio r)) • r.1,
    √(gather (‖r.1‖ ^ 2) (ratio r) / (3 + ‖r.1‖ ^ 2)) • r.2)

theorem norm_sqrt_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : ‖√a • z‖ ^ 2 = a * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ha]

theorem norm_inv_sqrt_smul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : ‖(√a)⁻¹ • z‖ ^ 2 = ‖z‖ ^ 2 / a := by
  rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt ha, inv_mul_eq_div]

/-- The squared modulus of the first coordinate of the image. -/
theorem norm_sq_toDiscs_fst {q : ℂ × ℂ} (h : 0 < 1 - ‖q.2‖ ^ 2) :
    ‖(toDiscs q).1‖ ^ 2 = ‖q.1‖ ^ 2 / (1 - ‖q.2‖ ^ 2) :=
  norm_inv_sqrt_smul h.le _

theorem spread_pos {P Q : ℝ} (h : 0 < 2 - P - Q + √(disc P Q)) : 0 < spread P Q :=
  div_pos two_pos h

/-- The normalised squared modulus of the second coordinate of the image. -/
theorem ratio_toDiscs {q : ℂ × ℂ} (h : 0 < 1 - ‖q.2‖ ^ 2)
    (h' : 0 < 2 - ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 + √(disc (‖q.1‖ ^ 2) (‖q.2‖ ^ 2))) :
    ratio (toDiscs q) = ‖q.2‖ ^ 2 * spread (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) := by
  have h1 : 0 < 3 + ‖q.1‖ ^ 2 / (1 - ‖q.2‖ ^ 2) := by positivity
  rw [ratio, norm_sq_toDiscs_fst h, toDiscs, stretchSnd,
    norm_sqrt_smul (mul_pos h1 (spread_pos h')).le]
  field_simp

/-- The inverse undoes the map. -/
theorem ofDiscs_toDiscs {q : ℂ × ℂ} (h : 0 < 1 - ‖q.2‖ ^ 2) (hd : 0 ≤ disc (‖q.1‖ ^ 2) (‖q.2‖ ^ 2))
    (h' : 0 < 2 - ‖q.1‖ ^ 2 - ‖q.2‖ ^ 2 + √(disc (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)))
    (h'' : 0 < 1 + (1 - ‖(toDiscs q).1‖ ^ 2) * ratio (toDiscs q) - ratio (toDiscs q) ^ 2) :
    ofDiscs (toDiscs q) = q := by
  have h1 : 0 < 3 + ‖q.1‖ ^ 2 / (1 - ‖q.2‖ ^ 2) := by positivity
  have hm := spread_pos h'
  have h2 : gather (‖(toDiscs q).1‖ ^ 2) (ratio (toDiscs q)) =
      (spread (‖q.1‖ ^ 2) (‖q.2‖ ^ 2))⁻¹ := by
    rw [gather, div_eq_iff h''.ne', eq_inv_mul_iff_mul_eq₀ hm.ne', norm_sq_toDiscs_fst h,
      ratio_toDiscs h h']
    exact spread_mul hd h'.ne' h.ne'
  rw [ofDiscs, h2, ratio_toDiscs h h', mul_inv_cancel_right₀ hm.ne', norm_sq_toDiscs_fst h]
  refine Prod.ext ?_ ?_
  · show √(1 - ‖q.2‖ ^ 2) • (√(1 - ‖q.2‖ ^ 2))⁻¹ • q.1 = q.1
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]
  · show √(_ / _) • √(_ * _) • q.2 = q.2
    rw [smul_smul, ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div, mul_left_comm,
      inv_mul_cancel₀ hm.ne', mul_one, div_self h1.ne', Real.sqrt_one, one_smul]

/-- The squared moduli of the coordinates of the point with given image. -/
theorem norm_sq_ofDiscs {r : ℂ × ℂ} (h : IsOuter (‖r.1‖ ^ 2) (ratio r)) :
    ‖(ofDiscs r).1‖ ^ 2 = (1 - ratio r * gather (‖r.1‖ ^ 2) (ratio r)) * ‖r.1‖ ^ 2 ∧
      ‖(ofDiscs r).2‖ ^ 2 = ratio r * gather (‖r.1‖ ^ 2) (ratio r) := by
  have h2 := h.gather_pos
  refine ⟨norm_sqrt_smul h.one_sub_pos.le _, ?_⟩
  rw [ofDiscs, norm_sqrt_smul (by positivity), ratio]
  field_simp

/-- The points of the open ball are mapped to the points with `|u| < 1`. -/
theorem norm_sq_ofDiscs_lt_one {r : ℂ × ℂ} (h : IsOuter (‖r.1‖ ^ 2) (ratio r)) (h' : ‖r.1‖ < 1) :
    ‖(ofDiscs r).1‖ ^ 2 + ‖(ofDiscs r).2‖ ^ 2 < 1 := by
  rw [(norm_sq_ofDiscs h).1, (norm_sq_ofDiscs h).2]
  nlinarith [h.one_sub_pos, (sq_lt_one_iff₀ (norm_nonneg r.1)).2 h']

/-- The map undoes the inverse. -/
theorem toDiscs_ofDiscs {r : ℂ × ℂ} (h : IsOuter (‖r.1‖ ^ 2) (ratio r)) :
    toDiscs (ofDiscs r) = r := by
  have h1 := h.one_sub_pos
  have h2 := h.gather_pos
  have h3 : 0 < 3 + ‖r.1‖ ^ 2 := by positivity
  obtain ⟨hP, hQ⟩ := norm_sq_ofDiscs h
  rw [toDiscs, stretchFst, stretchSnd, hP, hQ, h.spread_eq, mul_div_cancel_left₀ _ h1.ne']
  refine Prod.ext ?_ ?_
  · show (√_)⁻¹ • √_ • r.1 = r.1
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]
  · show √(_ * _) • √(_ / _) • r.2 = r.2
    rw [smul_smul, ← Real.sqrt_mul (by positivity), mul_assoc, mul_div_assoc',
      inv_mul_cancel₀ h2.ne', mul_one_div_cancel h3.ne', Real.sqrt_one, one_smul]

/-- The moduli of the image of an inner point. -/
theorem isOuter_toDiscs {q : ℂ × ℂ} (h : IsInner (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) :
    IsOuter (‖(toDiscs q).1‖ ^ 2) (ratio (toDiscs q)) := by
  have h1 := sub_pos.2 h.lt_one
  rw [norm_sq_toDiscs_fst h1, ratio_toDiscs h1 h.denom_pos]
  exact ⟨div_nonneg h.1 h1.le, (div_le_one h1).2 (by linarith [h.2.2.1]),
    mul_nonneg h.2.1 (spread_pos h.denom_pos).le, h.mul_spread_lt_one⟩

/-- The squared moduli are smooth. -/
theorem contDiff_norm_sq_fst : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ

theorem contDiff_norm_sq_snd : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.2‖ ^ 2 := contDiff_snd.norm_sq ℝ

/-- The discriminant is smooth. -/
theorem contDiff_disc : ContDiff ℝ ∞ fun q : ℂ × ℂ => disc (‖q.1‖ ^ 2) (‖q.2‖ ^ 2) := by
  have h1 := contDiff_norm_sq_fst
  have h2 := contDiff_norm_sq_snd
  unfold disc
  exact (((contDiff_const.sub h1).sub h2).pow 2).sub
    ((contDiff_const.mul h2).mul (contDiff_const.sub h2))

/-- The factors are smooth at the inner points. -/
theorem contDiffAt_stretchFst {q : ℂ × ℂ} (h : IsInner (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) :
    ContDiffAt ℝ ∞ stretchFst q := by
  have hQ := sub_pos.2 h.lt_one
  exact (((contDiffAt_const (c := (1 : ℝ))).sub contDiff_norm_sq_snd.contDiffAt).sqrt hQ.ne').inv
    (Real.sqrt_pos.2 hQ).ne'

theorem contDiffAt_stretchSnd {q : ℂ × ℂ} (h : IsInner (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) :
    ContDiffAt ℝ ∞ stretchSnd q := by
  have h1 := contDiff_norm_sq_fst.contDiffAt (x := q)
  have h2 := contDiff_norm_sq_snd.contDiffAt (x := q)
  have hQ := sub_pos.2 h.lt_one
  have h4 : 0 < 3 + ‖q.1‖ ^ 2 / (1 - ‖q.2‖ ^ 2) := by positivity
  have h5 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => spread (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) q :=
    contDiffAt_const.div (((contDiffAt_const.sub h1).sub h2).add
      (contDiff_disc.contDiffAt.sqrt h.disc_pos.ne')) h.denom_pos.ne'
  exact ((contDiffAt_const.add
    (h1.div ((contDiffAt_const (c := (1 : ℝ))).sub h2) hQ.ne')).mul h5).sqrt
      (mul_pos h4 (spread_pos h.denom_pos)).ne'

/-- The map is smooth at the inner points. -/
theorem contDiffAt_toDiscs {q : ℂ × ℂ} (h : IsInner (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) :
    ContDiffAt ℝ ∞ toDiscs q :=
  ((contDiffAt_stretchFst h).smul contDiffAt_fst).prodMk
    ((contDiffAt_stretchSnd h).smul contDiffAt_snd)

/-- The derivative of the map at the origin is complex linear and injective. -/
theorem exists_hasFDerivAt_toDiscs :
    ∃ A : ℂ × ℂ →L[ℂ] ℂ × ℂ, Function.Injective A ∧
      HasFDerivAt toDiscs (A.restrictScalars ℝ) 0 := by
  have h : IsInner (‖(0 : ℂ × ℂ).1‖ ^ 2) (‖(0 : ℂ × ℂ).2‖ ^ 2) := by simp [IsInner]
  refine ⟨(((stretchFst 0 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (((stretchSnd 0 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ), fun v w hvw => ?_, ?_⟩
  · have h1 : stretchFst 0 ≠ 0 := by simp [stretchFst]
    have h2 : stretchSnd 0 ≠ 0 := by
      have := spread_pos h.denom_pos
      simp only [stretchSnd, Prod.fst_zero, Prod.snd_zero, norm_zero] at this ⊢
      exact (Real.sqrt_pos.2 (by positivity)).ne'
    exact Prod.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h1) (congrArg Prod.fst hvw))
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2) (congrArg Prod.snd hvw))
  have h1 := (((contDiffAt_stretchFst h).differentiableAt (by simp)).hasFDerivAt.smul
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ))).prodMk
    (((contDiffAt_stretchSnd h).differentiableAt (by simp)).hasFDerivAt.smul
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℂ)))
  refine h1.congr_fderiv ?_
  ext v <;> simp

/-- The normalised squared modulus is smooth. -/
theorem contDiff_ratio : ContDiff ℝ ∞ ratio :=
  contDiff_norm_sq_snd.div (contDiff_const.add contDiff_norm_sq_fst) fun q => by positivity

/-- The inverse is smooth at the outer points. -/
theorem contDiffAt_ofDiscs {r : ℂ × ℂ} (h : IsOuter (‖r.1‖ ^ 2) (ratio r)) :
    ContDiffAt ℝ ∞ ofDiscs r := by
  have h1 := contDiff_norm_sq_fst.contDiffAt (x := r)
  have h2 := contDiff_ratio.contDiffAt (x := r)
  have h3 : 0 < 3 + ‖r.1‖ ^ 2 := by positivity
  have h4 : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ => gather (‖r.1‖ ^ 2) (ratio r)) r :=
    ((contDiffAt_const.sub h1).sub h2).div
      ((contDiffAt_const.add ((contDiffAt_const.sub h1).mul h2)).sub (h2.pow 2)) h.denom_pos.ne'
  exact (((contDiffAt_const.sub (h2.mul h4)).sqrt h.one_sub_pos.ne').smul contDiffAt_fst).prodMk
    (((h4.div (contDiffAt_const.add h1) h3.ne').sqrt
      (div_pos h.gather_pos h3).ne').smul contDiffAt_snd)

/-- The inverse undoes the map near an inner point. -/
theorem eventually_ofDiscs_toDiscs {q : ℂ × ℂ} (h : IsInner (‖q.1‖ ^ 2) (‖q.2‖ ^ 2)) :
    ∀ᶠ q' in 𝓝 q, ofDiscs (toDiscs q') = q' := by
  have hc := (contDiffAt_toDiscs h).continuousAt
  have h1 := contDiff_norm_sq_fst.continuous.continuousAt (x := q)
  have h2 := contDiff_norm_sq_snd.continuous.continuousAt (x := q)
  have hd := contDiff_disc.continuous.continuousAt (x := q)
  have h3 := (contDiff_norm_sq_fst.continuous.continuousAt (x := toDiscs q)).comp hc
  have h4 := (contDiff_ratio.continuous.continuousAt (x := toDiscs q)).comp hc
  filter_upwards [(continuousAt_const.sub h2).eventually (lt_mem_nhds (sub_pos.2 h.lt_one)),
    hd.eventually (lt_mem_nhds h.disc_pos),
    (((continuousAt_const.sub h1).sub h2).add hd.sqrt).eventually (lt_mem_nhds h.denom_pos),
    ((continuousAt_const.add ((continuousAt_const.sub h3).mul h4)).sub (h4.pow 2)).eventually
      (lt_mem_nhds (isOuter_toDiscs h).denom_pos)] with q' e1 e2 e3 e4
  exact ofDiscs_toDiscs e1 e2.le e3 e4

/-- The map on the solid torus. -/
theorem toDiscs_torus {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ < 1) :
    toDiscs ((√(1 + ‖b‖ ^ 2))⁻¹ • a, (√(1 + ‖b‖ ^ 2))⁻¹ • (a * b)) = (a, (2 : ℝ) • (a * b)) := by
  have h0 : 0 < 1 + ‖b‖ ^ 2 := by positivity
  have hc := Real.sqrt_pos.2 h0
  have h1 : ‖b‖ ^ 2 < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).2 hb
  have h2 : 1 - ‖b‖ ^ 2 / (1 + ‖b‖ ^ 2) = 1 / (1 + ‖b‖ ^ 2) := by
    field_simp
    ring
  have h3 : spread (1 / (1 + ‖b‖ ^ 2)) (‖b‖ ^ 2 / (1 + ‖b‖ ^ 2)) = 1 + ‖b‖ ^ 2 := by
    rw [← h2, spread_one_sub, h2, one_div, inv_inv]
    rw [div_le_div_iff₀ h0 two_pos]
    linarith
  have h4 : √((3 + 1) * (1 + ‖b‖ ^ 2)) = 2 * √(1 + ‖b‖ ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), show (3 : ℝ) + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [toDiscs, stretchFst, stretchSnd]
  simp only [norm_inv_sqrt_smul h0.le, norm_mul, ha, one_mul, one_pow]
  rw [h2, h3, div_self (by positivity), h4, one_div, Real.sqrt_inv, inv_inv, smul_smul, smul_smul,
    mul_inv_cancel₀ hc.ne', one_smul, mul_inv_cancel_right₀ hc.ne']

end Published5.BallChart

end
