/-
The map which opens the slit at the top of the space of a handle.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The slit map of a handle

At the top of the space of a handle the circle along which the unit discs meet is a corner, and
the glued surface runs over it.  In a plane across the circle let `b` be the signed distance below
the top, positive over the first disc, and `a` the distance from the circle, so that the top is
the two sides of the slit `b = 0`, `0 ≤ a`.  The slit map takes the depth `η` below the glued
surface and the coordinate `ρ` across its seam to such a pair `(b, a)`:

* on the top, `η = 0`, it is `a = |ρ| / 2` up to `|ρ| = 2` and `|ρ| - 1` beyond;
* from `|ρ| = 2` outwards it is straight, `b = ±η` and `a = |ρ| - 1`;
* for `η > 0` it is smooth with bijective derivative and injective, and it covers a neighbourhood
  of the slit.

## Main definitions

* `FarTopology.ConformalBlocks.HandleSlit.slope`: the odd profile, `±1` outside `[-1, 1]`.
* `FarTopology.ConformalBlocks.HandleSlit.side`, `width`: the two coordinates `b`, `a`.

## Main results

* `contDiffAt_side`, `contDiffAt_width`, `eq_zero_of_fderiv`: regularity below the top.
* `eq_of_side_width`: injectivity below the top.
* `exists_side_width`: the neighbourhood of the slit is covered.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.HandleSlit

/-- The odd profile: it rises from `-1` to `1` on `[-1, 1]`. -/
def slope (s : ℝ) : ℝ :=
  2 * Real.smoothTransition ((s + 1) / 2) - 1

/-- The profile is smooth. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2))).sub contDiff_const

/-- The profile is odd. -/
theorem slope_neg (s : ℝ) : slope (-s) = -slope s := by
  rw [slope, slope, show (-s + 1) / 2 = 1 - (s + 1) / 2 by ring, Real.smoothTransition_one_sub]
  ring

/-- The profile vanishes at `0`. -/
theorem slope_zero : slope 0 = 0 := by
  rw [slope, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]
  norm_num

/-- The profile is `1` from `1` on. -/
theorem slope_of_one_le {s : ℝ} (hs : 1 ≤ s) : slope s = 1 := by
  rw [slope, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The profile is `-1` up to `-1`. -/
theorem slope_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : slope s = -1 := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The profile takes values in `[-1, 1]`. -/
theorem abs_slope_le (s : ℝ) : |slope s| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg ((s + 1) / 2)
  have h₁ := Real.smoothTransition.le_one ((s + 1) / 2)
  rw [slope, abs_le]
  constructor <;> linarith

/-- The profile is monotone. -/
theorem monotone_slope : Monotone slope := fun x y h => by
  have := Real.smoothTransition.monotone (show (x + 1) / 2 ≤ (y + 1) / 2 by linarith)
  simp only [slope]
  linarith

/-- The profile is positive at positive arguments. -/
theorem slope_pos {s : ℝ} (hs : 0 < s) : 0 < slope s := by
  have := Real.half_lt_smoothTransition (show 1 / 2 < (s + 1) / 2 by linarith)
  simp only [slope]
  linarith

/-- The product of the argument and the profile is nonnegative. -/
theorem mul_slope_nonneg (s : ℝ) : 0 ≤ s * slope s := by
  rcases le_or_gt 0 s with h | h
  · refine mul_nonneg h ?_
    rw [← slope_zero]
    exact monotone_slope h
  · have h' := slope_pos (neg_pos.2 h)
    rw [slope_neg] at h'
    nlinarith

/-- The profile vanishes only at `0`. -/
theorem slope_eq_zero {s : ℝ} (h : slope s = 0) : s = 0 := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have h' := slope_pos (neg_pos.2 hs)
    rw [slope_neg, h, neg_zero] at h'
    exact absurd h' (lt_irrefl _)
  · exact hs
  · exact absurd h (slope_pos hs).ne'

/-- The derivative of the profile. -/
theorem hasDerivAt_slope (s : ℝ) :
    HasDerivAt slope (deriv Real.smoothTransition ((s + 1) / 2)) s := by
  have h := ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((s + 1) / 2)).hasDerivAt.comp s
      (((hasDerivAt_id s).add_const (1 : ℝ)).div_const 2)).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  exact h.congr_deriv (by ring)

/-- The derivative of the profile is nonnegative. -/
theorem deriv_slope_nonneg (s : ℝ) : 0 ≤ deriv slope s :=
  monotone_slope.deriv_nonneg

/-- Outside `(-1, 1)` the derivative of the profile vanishes. -/
theorem deriv_slope_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : deriv slope s = 0 := by
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [slope_of_one_le hs]
    exact (le_abs_self _).trans (abs_slope_le y)
  · rw [abs_of_neg h] at hs
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [slope_of_le_neg_one (by linarith)]
    exact (abs_le.1 (abs_slope_le y)).1

/-- At `0` the profile increases. -/
theorem deriv_slope_zero_pos : 0 < deriv slope 0 := by
  rw [(hasDerivAt_slope 0).deriv]
  exact Real.deriv_smoothTransition_pos (by norm_num) (by norm_num)

/-- The distance `b` below the top, signed by the side. -/
def side (η ρ : ℝ) : ℝ :=
  η * slope (ρ / η)

/-- The coordinate along the slit before it is bent at `2`. -/
def reach (η ρ : ℝ) : ℝ :=
  ρ * slope (ρ / η)

/-- The bend at `2`, sharper and sharper towards the top. -/
def bend (η q : ℝ) : ℝ :=
  q / 2 - η + (q / 2 - 1 + η) * Real.smoothTransition ((q - 2) / (2 * η) + 1)

/-- The coordinate `a` along the slit on the top. -/
def topWidth (ρ : ℝ) : ℝ :=
  |ρ| / 2 + max (|ρ| / 2 - 1) 0

/-- The coordinate `a` along the slit. -/
def width (η ρ : ℝ) : ℝ :=
  if η = 0 then topWidth ρ else bend η (reach η ρ)

/-- On the top the distance below the top vanishes. -/
theorem side_zero_left (ρ : ℝ) : side 0 ρ = 0 :=
  zero_mul _

/-- The coordinate along the slit on the top. -/
theorem width_zero_left (ρ : ℝ) : width 0 ρ = topWidth ρ :=
  if_pos rfl

/-- The coordinate along the slit below the top. -/
theorem width_of_pos {η : ℝ} (hη : 0 < η) (ρ : ℝ) : width η ρ = bend η (reach η ρ) :=
  if_neg hη.ne'

/-- The distance below the top is odd in `ρ`. -/
theorem side_neg (η ρ : ℝ) : side η (-ρ) = -side η ρ := by
  rw [side, side, neg_div, slope_neg, mul_neg]

/-- The coordinate along the slit is even in `ρ`. -/
theorem width_neg (η ρ : ℝ) : width η (-ρ) = width η ρ := by
  rw [width, width, reach, reach, neg_div, slope_neg, neg_mul_neg, topWidth, topWidth, abs_neg]

/-- The distance below the top is at most the depth. -/
theorem abs_side_le {η : ℝ} (hη : 0 ≤ η) (ρ : ℝ) : |side η ρ| ≤ η := by
  rw [side, abs_mul, abs_of_nonneg hη]
  exact mul_le_of_le_one_right hη (abs_slope_le _)

/-- Below the top the two sides are told apart by the sign of `b`. -/
theorem side_pos {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) : 0 < side η ρ :=
  mul_pos hη (slope_pos (div_pos hρ hη))

/-- Below the top the middle is exactly `b = 0`. -/
theorem side_eq_zero {η ρ : ℝ} (hη : 0 < η) : side η ρ = 0 ↔ ρ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, side, zero_div, slope_zero, mul_zero]⟩
  exact (div_eq_zero_iff.1 (slope_eq_zero ((mul_eq_zero.1 h).resolve_left hη.ne'))).resolve_right
    hη.ne'

/-- Outside the cone the signed distance has the depth as absolute value. -/
theorem side_of_le {η ρ : ℝ} (hη : 0 ≤ η) (h : η ≤ ρ) : side η ρ = η := by
  rcases hη.eq_or_lt with h0 | h0
  · rw [← h0, side_zero_left]
  · rw [side, slope_of_one_le ((one_le_div h0).2 h), mul_one]

/-- Outside the cone the reach is the length. -/
theorem reach_of_le {η ρ : ℝ} (hη : 0 < η) (h : η ≤ |ρ|) : reach η ρ = |ρ| := by
  rcases le_or_gt 0 ρ with h' | h'
  · rw [abs_of_nonneg h'] at h ⊢
    rw [reach, slope_of_one_le ((one_le_div hη).2 h), mul_one]
  · rw [abs_of_neg h'] at h ⊢
    rw [reach, slope_of_le_neg_one (by rw [div_le_iff₀ hη]; linarith), mul_neg_one]

/-- The reach is nonnegative. -/
theorem reach_nonneg {η : ℝ} (hη : 0 < η) (ρ : ℝ) : 0 ≤ reach η ρ := by
  have h := mul_slope_nonneg (ρ / η)
  rw [reach, show ρ * slope (ρ / η) = η * (ρ / η * slope (ρ / η)) by field_simp]
  exact mul_nonneg hη.le h

/-- The reach is at most the length. -/
theorem reach_le (η ρ : ℝ) : reach η ρ ≤ |ρ| := by
  refine (le_abs_self _).trans ?_
  rw [reach, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_slope_le _)

/-- The reach differs from the length by at most twice the depth. -/
theorem abs_reach_sub_le {η : ℝ} (hη : 0 < η) (ρ : ℝ) : |reach η ρ - (|ρ|)| ≤ 2 * η := by
  rcases le_or_gt η |ρ| with h | h
  · rw [reach_of_le hη h, sub_self, abs_zero]
    linarith
  · rw [abs_le]
    have := reach_nonneg hη ρ
    have := reach_le η ρ
    constructor <;> linarith

/-- The bend is half the reach up to `2 - 2 η`. -/
theorem bend_of_le {η q : ℝ} (hη : 0 < η) (h : q ≤ 2 - 2 * η) : bend η q = q / 2 - η := by
  rw [bend, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  have : (q - 2) / (2 * η) ≤ -1 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- The bend is the reach less `1` from `2` on. -/
theorem bend_of_ge {η q : ℝ} (hη : 0 < η) (h : 2 ≤ q) : bend η q = q - 1 := by
  rw [bend, Real.smoothTransition.one_of_one_le]
  · ring
  · have : 0 ≤ (q - 2) / (2 * η) := div_nonneg (by linarith) (by linarith)
    linarith

/-- The bend is smooth below the top. -/
theorem contDiffAt_bend {η q : ℝ} (hη : η ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bend p.1 p.2) (η, q) := by
  refine ((contDiffAt_snd.div_const 2).sub contDiffAt_fst).add
    ((((contDiffAt_snd.div_const 2).sub contDiffAt_const).add contDiffAt_fst).mul
      (Real.smoothTransition.contDiffAt.comp (η, q) ?_))
  exact (((contDiffAt_snd.sub contDiffAt_const).div (contDiffAt_const.mul contDiffAt_fst)
    (mul_ne_zero two_ne_zero hη))).add contDiffAt_const

/-- The bend increases in the reach, at a positive rate. -/
theorem exists_hasDerivAt_bend {η : ℝ} (hη : 0 < η) (q : ℝ) :
    ∃ d > (0 : ℝ), HasDerivAt (bend η) d q := by
  set u := (q - 2) / (2 * η) + 1 with hu
  have h₁ : HasDerivAt (fun x : ℝ => (x - 2) / (2 * η) + 1) (1 / (2 * η)) q :=
    (((hasDerivAt_id q).sub_const (2 : ℝ)).div_const (2 * η)).add_const (1 : ℝ)
  have h₂ := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    u).hasDerivAt).comp q h₁
  have h₃ : HasDerivAt (fun x : ℝ => x / 2 - η) (1 / 2) q :=
    ((hasDerivAt_id q).div_const 2).sub_const η
  have h₄ : HasDerivAt (fun x : ℝ => x / 2 - 1 + η) (1 / 2) q :=
    (((hasDerivAt_id q).div_const 2).sub_const (1 : ℝ)).add_const η
  refine ⟨_, ?_, h₃.add (h₄.mul h₂)⟩
  have hσ := Real.smoothTransition.nonneg u
  have hd : 0 ≤ (q / 2 - 1 + η) * deriv Real.smoothTransition u := by
    rcases le_or_gt u 0 with h | h
    · rw [show deriv Real.smoothTransition u = 0 from IsLocalMin.deriv_eq_zero
        (Eventually.of_forall fun y => by
          rw [Real.smoothTransition.zero_of_nonpos h]; exact Real.smoothTransition.nonneg y),
        mul_zero]
    · refine mul_nonneg ?_ Real.smoothTransition.monotone.deriv_nonneg
      have h' : u * (2 * η) = q - 2 + 2 * η := by rw [hu]; field_simp
      nlinarith
  have h' : 0 < 1 / (2 * η) := by positivity
  have := mul_nonneg hd h'.le
  nlinarith

/-- The bend is strictly increasing in the reach. -/
theorem strictMono_bend {η : ℝ} (hη : 0 < η) : StrictMono (bend η) :=
  strictMono_of_deriv_pos fun q => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_bend hη q
    rwa [h.deriv]

/-- The bend differs from the top coordinate by at most twice the depth. -/
theorem abs_bend_sub_le {η : ℝ} (hη : 0 < η) (q : ℝ) :
    |bend η q - (q / 2 + max (q / 2 - 1) 0)| ≤ 2 * η := by
  rcases le_or_gt q (2 - 2 * η) with h | h
  · rw [bend_of_le hη h, max_eq_right (by linarith)]
    rw [abs_le]
    constructor <;> linarith
  rcases le_or_gt 2 q with h' | h'
  · rw [bend_of_ge hη h', max_eq_left (by linarith), abs_le]
    constructor <;> linarith
  · rw [max_eq_right (by linarith), bend, abs_le]
    have h₀ := Real.smoothTransition.nonneg ((q - 2) / (2 * η) + 1)
    have h₁ := Real.smoothTransition.le_one ((q - 2) / (2 * η) + 1)
    constructor <;> nlinarith

/-- The coordinate along the slit differs from that on the top by at most four times the
depth. -/
theorem abs_width_sub_le {η : ℝ} (hη : 0 ≤ η) (ρ : ℝ) : |width η ρ - topWidth ρ| ≤ 4 * η := by
  rcases hη.eq_or_lt with h | h
  · rw [← h, width_zero_left, sub_self, abs_zero, mul_zero]
  rw [width_of_pos h, topWidth]
  have h₁ := abs_le.1 (abs_bend_sub_le h (reach η ρ))
  have h₂ := abs_le.1 (abs_reach_sub_le h ρ)
  have h₃ : reach η ρ ≤ |ρ| := reach_le η ρ
  have h₄ : max (reach η ρ / 2 - 1) 0 ≤ max (|ρ| / 2 - 1) 0 := max_le_max (by linarith) le_rfl
  have h₅ : max (|ρ| / 2 - 1) 0 - η ≤ max (reach η ρ / 2 - 1) 0 := by
    rw [sub_le_iff_le_add]
    refine max_le ?_ ?_
    · linarith [le_max_left (reach η ρ / 2 - 1) 0]
    · linarith [le_max_right (reach η ρ / 2 - 1) 0]
  rw [abs_le]
  constructor <;> linarith

/-- The coordinate on the top is continuous. -/
theorem continuous_topWidth : Continuous topWidth := by
  unfold topWidth
  fun_prop

/-- The coordinate on the top is nonnegative. -/
theorem topWidth_nonneg (ρ : ℝ) : 0 ≤ topWidth ρ :=
  add_nonneg (by positivity) (le_max_right _ _)

/-- The coordinate on the top up to `2`. -/
theorem topWidth_of_le {ρ : ℝ} (h : |ρ| ≤ 2) : topWidth ρ = |ρ| / 2 := by
  rw [topWidth, max_eq_right (by linarith), add_zero]

/-- The coordinate on the top determines the length. -/
theorem abs_eq_of_topWidth_eq {ρ ρ' : ℝ} (h : topWidth ρ = topWidth ρ') : |ρ| = |ρ'| := by
  rcases lt_trichotomy |ρ| |ρ'| with h' | h' | h'
  · have : max (|ρ| / 2 - 1) 0 ≤ max (|ρ'| / 2 - 1) 0 := max_le_max (by linarith) le_rfl
    simp only [topWidth] at h
    linarith
  · exact h'
  · have : max (|ρ'| / 2 - 1) 0 ≤ max (|ρ| / 2 - 1) 0 := max_le_max (by linarith) le_rfl
    simp only [topWidth] at h
    linarith

/-- From `2` outwards the map is straight. -/
theorem width_of_two_le {η ρ : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 2) (h : 2 ≤ |ρ|) :
    width η ρ = |ρ| - 1 := by
  rcases hη.eq_or_lt with h0 | h0
  · rw [← h0, width_zero_left, topWidth, max_eq_left (by linarith)]
    ring
  · rw [width_of_pos h0, reach_of_le h0 (hη'.trans h), bend_of_ge h0 h]

/-- The coordinate along the slit is at least minus the depth. -/
theorem neg_le_width {η : ℝ} (hη : 0 ≤ η) (ρ : ℝ) : -η ≤ width η ρ := by
  rcases hη.eq_or_lt with h | h
  · rw [← h, neg_zero, width_zero_left]
    exact topWidth_nonneg ρ
  rw [width_of_pos h]
  have h0 : bend η 0 ≤ bend η (reach η ρ) := (strictMono_bend h).monotone (reach_nonneg h ρ)
  rcases le_or_gt η 1 with h1 | h1
  · rw [bend_of_le h (by linarith)] at h0
    linarith
  · have := Real.smoothTransition.nonneg ((0 - 2) / (2 * η) + 1)
    simp only [bend] at h0 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) this]

/-- In the cone the coordinate along the slit is affine in the reach. -/
theorem width_of_lt {η ρ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (h : |ρ| < η) :
    width η ρ = reach η ρ / 2 - η := by
  rw [width_of_pos hη, bend_of_le hη]
  linarith [reach_le η ρ]

/-- In the cone the point lies behind the lines through the edge. -/
theorem width_lt_of_lt {η ρ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (h : |ρ| < η) :
    width η ρ < -(|side η ρ| / 2) := by
  have h1 := abs_side_le hη.le ρ
  have h2 := reach_le η ρ
  rw [width_of_lt hη hη' h]
  linarith

/-- Outside the cone the point lies in front of the lines through the edge. -/
theorem le_width_of_le {η ρ : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (h : η ≤ |ρ|) :
    -(|side η ρ| / 2) ≤ width η ρ := by
  have hs : |side η ρ| = η := by
    rcases le_or_gt 0 ρ with hρ | hρ
    · rw [abs_of_nonneg hρ] at h
      rw [side_of_le hη.le h, abs_of_pos hη]
    · rw [abs_of_neg hρ] at h
      rw [← neg_neg ρ, side_neg, abs_neg, side_of_le hη.le h, abs_of_pos hη]
  rw [hs, width_of_pos hη, reach_of_le hη h]
  refine le_trans (le_of_eq ?_) ((strictMono_bend hη).monotone h)
  rw [bend_of_le hη (by linarith)]
  ring

/-- The map is continuous up to the top. -/
theorem continuousOn_side : ContinuousOn (fun p : ℝ × ℝ => side p.1 p.2) {p | 0 ≤ p.1} := by
  intro p hp
  rcases (show 0 ≤ p.1 from hp).eq_or_lt with h | h
  · rw [ContinuousWithinAt, ← h, side_zero_left]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_)
      (h.symm ▸ continuous_fst.continuousWithinAt.tendsto (x := p))
    rw [Real.norm_eq_abs]
    exact abs_side_le hz _
  · exact (continuousAt_fst.mul (contDiff_slope.continuous.continuousAt.comp
      (continuousAt_snd.div continuousAt_fst h.ne'))).continuousWithinAt

/-- The map is continuous up to the top. -/
theorem continuousOn_width : ContinuousOn (fun p : ℝ × ℝ => width p.1 p.2) {p | 0 ≤ p.1} := by
  intro p hp
  rcases (show 0 ≤ p.1 from hp).eq_or_lt with h | h
  · rw [ContinuousWithinAt, ← h, width_zero_left]
    have h1 : Tendsto (fun z : ℝ × ℝ => topWidth z.2) (𝓝[{p | 0 ≤ p.1}] p)
        (𝓝 (topWidth p.2)) :=
      (continuous_topWidth.comp continuous_snd).continuousWithinAt.tendsto
    have h2 : Tendsto (fun z : ℝ × ℝ => width z.1 z.2 - topWidth z.2) (𝓝[{p | 0 ≤ p.1}] p)
        (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun z hz => ?_)
        (a := fun z => 4 * z.1) ?_
      · rw [Real.norm_eq_abs]
        exact abs_width_sub_le hz _
      · rw [show (0 : ℝ) = 4 * p.1 by rw [← h, mul_zero]]
        exact (continuous_fst.const_mul 4).continuousWithinAt.tendsto
    simpa using h2.add h1
  · refine (ContinuousAt.congr (f := fun z : ℝ × ℝ => bend z.1 (reach z.1 z.2))
      ?_ ?_).continuousWithinAt
    · exact ContinuousAt.comp (g := fun z : ℝ × ℝ => bend z.1 z.2)
        (f := fun z : ℝ × ℝ => (z.1, reach z.1 z.2))
        (contDiffAt_bend (η := p.1) (q := reach p.1 p.2) h.ne').continuousAt
        (continuousAt_fst.prodMk (continuousAt_snd.mul
          (contDiff_slope.continuous.continuousAt.comp
            (continuousAt_snd.div continuousAt_fst h.ne'))))
    · filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h)] with z hz
      exact (width_of_pos hz _).symm

/-- Below the top the signed distance is smooth. -/
theorem contDiffAt_side {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => side z.1 z.2) p :=
  contDiffAt_fst.mul (contDiff_slope.contDiffAt.comp p
    (contDiffAt_snd.div contDiffAt_fst hp.ne'))

/-- Below the top the reach is smooth. -/
theorem contDiffAt_reach {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => reach z.1 z.2) p :=
  contDiffAt_snd.mul (contDiff_slope.contDiffAt.comp p
    (contDiffAt_snd.div contDiffAt_fst hp.ne'))

/-- Below the top the coordinate along the slit is smooth. -/
theorem contDiffAt_width {p : ℝ × ℝ} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => width z.1 z.2) p := by
  refine ContDiffAt.congr_of_eventuallyEq ((contDiffAt_bend (q := reach p.1 p.2) hp.ne').comp p
    (contDiffAt_fst.prodMk (contDiffAt_reach hp))) ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with z hz
  exact width_of_pos hz _

/-- Below the top only the zero vector is killed by both differentials. -/
theorem eq_zero_of_fderiv {p v : ℝ × ℝ} (hp : 0 < p.1) (hp' : p.1 < 1 / 2)
    (hs : fderiv ℝ (fun z : ℝ × ℝ => side z.1 z.2) p v = 0)
    (hw : fderiv ℝ (fun z : ℝ × ℝ => width z.1 z.2) p v = 0) : v = 0 := by
  set s := p.2 / p.1
  set D := deriv slope s
  set β := slope s with hβ
  -- the derivative of the profile at the ratio
  have hr : HasFDerivAt (fun z : ℝ × ℝ => z.2 / z.1)
      (p.1⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        p.2 • ((-(p.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul
      ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
    refine (h.congr_fderiv (add_comm _ _)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    simp [div_eq_mul_inv]
  have hb := (hasDerivAt_slope s).comp_hasFDerivAt p hr
  rw [← (hasDerivAt_slope s).deriv] at hb
  have hside := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).mul hb
  have hreach := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul hb
  set w := v.2 - s * v.1 with hwdef
  have e₁ : β * v.1 + D * w = 0 := by
    rw [(show HasFDerivAt (fun z : ℝ × ℝ => side z.1 z.2) _ p from hside).fderiv] at hs
    simp only [Function.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] at hs
    rw [← hs, hwdef]
    simp only [β, D, s]
    field_simp
    ring
  have hq : fderiv ℝ (fun z : ℝ × ℝ => reach z.1 z.2) p v = β * v.2 + s * D * w := by
    rw [(show HasFDerivAt (fun z : ℝ × ℝ => reach z.1 z.2) _ p from hreach).fderiv]
    simp only [Function.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [hwdef]
    simp only [β, D, s]
    field_simp
    ring
  have hdreach := (contDiffAt_reach hp).differentiableAt (by simp)
  rcases lt_or_ge |p.2| p.1 with hc | hc
  · -- the cone
    have hev : (fun z : ℝ × ℝ => width z.1 z.2) =ᶠ[𝓝 p] fun z => reach z.1 z.2 / 2 - z.1 := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_fst).mem_nhds
        (show (abs ∘ Prod.snd) p < p.1 from hc),
        continuousAt_fst.eventually (gt_mem_nhds hp')] with z hz hz'
      exact width_of_lt ((abs_nonneg _).trans_lt hz) hz'.le hz
    have hd : HasFDerivAt (fun z : ℝ × ℝ => reach z.1 z.2 / 2 - z.1)
        ((2 : ℝ)⁻¹ • fderiv ℝ (fun z : ℝ × ℝ => reach z.1 z.2) p -
          ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      refine HasFDerivAt.sub ?_ hasFDerivAt_fst
      simpa [div_eq_inv_mul] using hdreach.hasFDerivAt.const_mul (2 : ℝ)⁻¹
    rw [hev.fderiv_eq, hd.fderiv] at hw
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, hq] at hw
    have e₂ : β * v.2 + s * D * w = 2 * v.1 := by linarith
    have e₃ : w * (β ^ 2 + 2 * D) = 0 := by
      rw [hwdef] at e₁ e₂ ⊢
      linear_combination β * e₂ + (2 - s * β) * e₁
    have hpos : 0 < β ^ 2 + 2 * D := by
      have hD : 0 ≤ D := deriv_slope_nonneg s
      rcases eq_or_ne β 0 with hb0 | hb0
      · have : s = 0 := slope_eq_zero hb0
        have : 0 < D := by rw [show D = deriv slope 0 by rw [← this]]; exact deriv_slope_zero_pos
        positivity
      · have : 0 < β ^ 2 := by positivity
        positivity
    have hw0 : w = 0 := (mul_eq_zero.1 e₃).resolve_right hpos.ne'
    rw [hw0, mul_zero, add_zero] at e₁ e₂
    have h1 : v.1 = 0 := by
      rcases mul_eq_zero.1 e₁ with hb0 | h1
      · rw [hb0] at e₂; linarith
      · exact h1
    have h2 : v.2 = 0 := by rw [hwdef, h1] at hw0; linarith
    exact Prod.ext h1 h2
  · -- outside the cone
    have hs1 : 1 ≤ |s| := by
      simp only [s, abs_div, abs_of_pos hp]
      exact (one_le_div hp).2 hc
    have hD : D = 0 := deriv_slope_eq_zero hs1
    have hb1 : β ≠ 0 := fun h => by
      rw [slope_eq_zero h, abs_zero] at hs1
      linarith
    rw [hD, zero_mul, add_zero] at e₁
    have h1 : v.1 = 0 := (mul_eq_zero.1 e₁).resolve_left hb1
    rw [hD, mul_zero, zero_mul, add_zero] at hq
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_bend hp (reach p.1 p.2)
    have hbd := ((contDiffAt_bend (q := reach p.1 p.2) hp.ne').differentiableAt
      (by simp)).hasFDerivAt
    have hcomp := hbd.comp p ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk hdreach.hasFDerivAt)
    have hev : (fun z : ℝ × ℝ => width z.1 z.2) =ᶠ[𝓝 p]
        (fun z : ℝ × ℝ => bend z.1 z.2) ∘ fun z => (z.1, reach z.1 z.2) := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with z hz
      exact width_of_pos hz _
    rw [hev.fderiv_eq, hcomp.fderiv] at hw
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', h1, hq] at hw
    set L := fderiv ℝ (fun z : ℝ × ℝ => bend z.1 z.2) (p.1, reach p.1 p.2)
    have hline : L (0, 1) = d :=
      (hbd.comp_hasDerivAt (reach p.1 p.2)
        ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id _))).unique hdb
    have hlin : L (0, β * v.2) = β * v.2 * d := by
      rw [show ((0 : ℝ), β * v.2) = (β * v.2) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hline,
        smul_eq_mul]
    rw [hlin] at hw
    exact Prod.ext h1
      ((mul_eq_zero.1 ((mul_eq_zero.1 hw).resolve_right hd.ne')).resolve_left hb1)

/-- Below the top the map is injective. -/
theorem eq_of_side_width {η η' ρ ρ' : ℝ} (hη : 0 < η) (h1 : η ≤ 1 / 2) (hη' : 0 < η')
    (h1' : η' ≤ 1 / 2) (hs : side η ρ = side η' ρ') (hw : width η ρ = width η' ρ') :
    η = η' ∧ ρ = ρ' := by
  wlog hρ : 0 ≤ ρ generalizing ρ ρ'
  · have := this (ρ := -ρ) (ρ' := -ρ') (by rw [side_neg, side_neg, hs])
      (by rw [width_neg, width_neg, hw]) (by linarith)
    exact ⟨this.1, neg_inj.1 this.2⟩
  have hρ' : 0 ≤ ρ' := by
    by_contra h
    have h2 := side_pos hη' (neg_pos.2 (not_le.1 h))
    rw [side_neg, ← hs] at h2
    rcases hρ.eq_or_lt with h3 | h3
    · rw [← h3, (side_eq_zero hη).2 rfl] at h2
      linarith
    · linarith [side_pos hη h3]
  rcases lt_or_ge ρ η with hc | hc <;> rcases lt_or_ge ρ' η' with hc' | hc'
  · -- both in the cone
    rw [width_of_lt hη h1 (by rwa [abs_of_nonneg hρ]),
      width_of_lt hη' h1' (by rwa [abs_of_nonneg hρ'])] at hw
    set s := ρ / η with hsdef
    set s' := ρ' / η' with hsdef'
    have e : η * slope s = η' * slope s' := hs
    have f : η * (s * slope s / 2 - 1) = η' * (s' * slope s' / 2 - 1) := by
      simp only [reach] at hw
      rw [hsdef, hsdef']
      field_simp
      field_simp at hw
      linarith
    rcases hρ.eq_or_lt with h3 | h3
    · have h4 : slope s' = 0 := by
        rw [hsdef, ← h3, zero_div, slope_zero, mul_zero] at e
        exact (mul_eq_zero.1 e.symm).resolve_left hη'.ne'
      have h5 : s' = 0 := slope_eq_zero h4
      rw [hsdef, ← h3, zero_div, h5] at f
      refine ⟨by linarith, ?_⟩
      rw [← h3]
      exact ((div_eq_zero_iff.1 (hsdef' ▸ h5)).resolve_right hη'.ne').symm
    · have hb : 0 < slope s := slope_pos (div_pos h3 hη)
      have hb' : 0 < slope s' := by
        by_contra h
        nlinarith
      have key : slope s * slope s' * (s' - s) / 2 = slope s - slope s' := by
        have h6 : η' * ((s' * slope s' / 2 - 1) * slope s - (s * slope s / 2 - 1) * slope s') =
            0 := by
          linear_combination (-slope s) * f + (s * slope s / 2 - 1) * e
        have h7 := (mul_eq_zero.1 h6).resolve_left hη'.ne'
        linarith
      have hss : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · have := monotone_slope h.le
          have := mul_pos (mul_pos hb hb') (sub_pos.2 h)
          linarith
        · exact h
        · have := monotone_slope h.le
          have := mul_pos (mul_pos hb hb') (sub_pos.2 h)
          linarith
      have hee : η = η' := by
        rw [hss] at e
        exact mul_right_cancel₀ hb'.ne' e
      refine ⟨hee, ?_⟩
      have : ρ / η = ρ' / η' := hss
      rw [hee] at this
      exact (div_left_inj' hη'.ne').1 this
  · have h2 := width_lt_of_lt hη h1 (by rwa [abs_of_nonneg hρ])
    have h3 := le_width_of_le hη' h1' (by rwa [abs_of_nonneg hρ'])
    rw [hs, hw] at h2
    linarith
  · have h2 := width_lt_of_lt hη' h1' (by rwa [abs_of_nonneg hρ'])
    have h3 := le_width_of_le hη h1 (by rwa [abs_of_nonneg hρ])
    rw [hs, hw] at h3
    linarith
  · -- both outside
    rw [side_of_le hη.le hc, side_of_le hη'.le hc'] at hs
    refine ⟨hs, ?_⟩
    rw [width_of_pos hη, width_of_pos hη', reach_of_le hη (by rwa [abs_of_nonneg hρ]),
      reach_of_le hη' (by rwa [abs_of_nonneg hρ']), abs_of_nonneg hρ, abs_of_nonneg hρ',
      ← hs] at hw
    exact (strictMono_bend hη).injective hw

/-- A neighbourhood of one side of the slit is covered by depths at most
`max b (-2 a)`. -/
theorem exists_side_width {b a : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) (ha : -(1 / 4) ≤ a) :
    ∃ η ρ, 0 ≤ η ∧ η ≤ max b (-2 * a) ∧ 0 ≤ ρ ∧ side η ρ = b ∧ width η ρ = a := by
  rcases le_or_gt (-(b / 2)) a with h | h
  · -- outside the cone
    let r := max (max b 2) (a + 1)
    have hr : b ≤ r := (le_max_left _ _).trans (le_max_left _ _)
    have hr2 : 2 ≤ r := (le_max_right _ _).trans (le_max_left _ _)
    have hcont : ContinuousOn (fun x : ℝ => width b x) (Icc b r) :=
      continuousOn_width.comp (continuousOn_const.prodMk continuousOn_id) fun x _ => hb
    have hlo : width b b ≤ a := by
      rcases hb.eq_or_lt with h0 | h0
      · rw [← h0, width_zero_left, topWidth, abs_zero]
        norm_num
        linarith
      · rw [width_of_pos h0, reach_of_le h0 (le_abs_self b), abs_of_pos h0,
          bend_of_le h0 (by linarith)]
        linarith
    have hhi : a ≤ width b r := by
      have h0 : 0 ≤ r := zero_le_two.trans hr2
      rw [width_of_two_le hb (by linarith) (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]
      linarith [le_max_right (max b 2) (a + 1)]
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hr hcont ⟨hlo, hhi⟩
    exact ⟨b, x, hb, le_max_left _ _, hb.trans hx.1, side_of_le hb hx.1, he⟩
  · -- the cone
    have hcont : Continuous fun s : ℝ => -a * slope s - b * (1 - s * slope s / 2) :=
      (continuous_const.mul contDiff_slope.continuous).sub (continuous_const.mul
        (continuous_const.sub ((continuous_id.mul contDiff_slope.continuous).div_const 2)))
    obtain ⟨s, hs, he⟩ := intermediate_value_Ico (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn
      (show (0 : ℝ) ∈ Ico _ _ from ⟨by rw [slope_zero]; linarith,
        by rw [slope_of_one_le le_rfl]; linarith⟩)
    simp only at he
    have h1 : s * slope s ≤ 1 := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_one₀ hs.2.le (abs_nonneg _) (abs_slope_le _))
    set D := 1 - s * slope s / 2 with hDdef
    have hD : 0 < D := by linarith
    have hη : 0 < -a / D := div_pos (by linarith) hD
    have hle : -a / D ≤ -2 * a := by
      rw [div_le_iff₀ hD]
      nlinarith
    refine ⟨-a / D, s * (-a / D), hη.le, hle.trans (le_max_right _ _), mul_nonneg hs.1 hη.le,
      ?_, ?_⟩
    · rw [side, mul_div_cancel_right₀ s hη.ne', div_mul_eq_mul_div, div_eq_iff hD.ne']
      linarith
    · rw [width_of_lt hη (hle.trans (by linarith))]
      · rw [reach, mul_div_cancel_right₀ s hη.ne']
        linear_combination (-1 : ℝ) * div_mul_cancel₀ (-a) hD.ne' + (-a / D) * hDdef
      · rw [abs_of_nonneg (mul_nonneg hs.1 hη.le)]
        exact mul_lt_of_lt_one_left hη hs.2

end FarTopology.ConformalBlocks.HandleSlit

end
