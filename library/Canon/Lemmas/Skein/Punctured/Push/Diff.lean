/-
The track of the curve which follows one of two curves crossing once and returns along the other.
-/
import Canon.Lemmas.Skein.Punctured.Push.Basic
import Canon.Lemmas.Skein.Punctured.Push.Profile

/-!
# The track of the difference

For a window function `f`, negative before the crossing and positive after it, this file
writes down the coordinates of a curve which runs along the first curve, turns round before the
crossing point while crossing the second curve, runs backwards along the second curve, and turns
round after the crossing point while crossing the first curve.

## Main definitions

* `Skein.Punctured.diffS`, `Skein.Punctured.diffY`: the two coordinates of the curve, for a
  scale `κ` and a distance `η`.

## Main results

* `Skein.Punctured.isTrack_diff`: these coordinates form a track of direction `-1`.
* `Skein.Punctured.exists_isTrack_neg_one`: a track of direction `-1`.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- A function which is affine near a point has its slope as derivative there. -/
theorem deriv_eq_of_eventually_affine {g : ℝ → ℝ} {A B u : ℝ}
    (h : ∀ᶠ v in 𝓝 u, g v = A * v + B) : deriv g u = A := by
  have h' : HasDerivAt (fun v : ℝ => A * v + B) A u := by
    simpa using ((hasDerivAt_id u).const_mul A).add_const B
  exact (h'.congr_of_eventuallyEq h).deriv

/-- A smooth absolute value: `x ↦ x * signStep (x / κ)` is `|x|` for `|x| ≥ κ`. -/
def diffTurn (κ x : ℝ) : ℝ :=
  x * signStep (x / κ)

/-- A smooth switch: `0` for `x ≤ -5 κ` and `1` for `x ≥ -4 κ`. -/
def diffGate (κ x : ℝ) : ℝ :=
  Real.smoothTransition (x / κ + 5)

/-- A smooth step: `-1` for `x ≤ -3 κ`, `x / (3 κ)` for `|x| ≤ 3 κ / 2`, `1` for `x ≥ 3 κ`. -/
def diffBend (κ x : ℝ) : ℝ :=
  signStep (x / (3 * κ))

/-- The smooth absolute value is smooth. -/
theorem contDiff_diffTurn (κ : ℝ) : ContDiff ℝ ∞ (diffTurn κ) :=
  contDiff_id.mul (contDiff_signStep.comp (contDiff_id.div_const κ))

/-- The switch is smooth. -/
theorem contDiff_diffGate (κ : ℝ) : ContDiff ℝ ∞ (diffGate κ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const κ).add contDiff_const)

/-- The step is smooth. -/
theorem contDiff_diffBend (κ : ℝ) : ContDiff ℝ ∞ (diffBend κ) :=
  contDiff_signStep.comp (contDiff_id.div_const (3 * κ))

section Scale

variable {κ x : ℝ}

/-- The smooth absolute value is the identity on `[κ, ∞)`. -/
theorem diffTurn_of_le (hκ : 0 < κ) (hx : κ ≤ x) : diffTurn κ x = x := by
  rw [diffTurn, signStep_of_one_le ((one_le_div₀ hκ).2 hx), mul_one]

/-- The smooth absolute value is `x ↦ -x` on `(-∞, -κ]`. -/
theorem diffTurn_of_le_neg (hκ : 0 < κ) (hx : x ≤ -κ) : diffTurn κ x = -x := by
  rw [diffTurn, signStep_of_le_neg_one ((div_le_iff₀ hκ).2 (by linarith)), mul_neg_one]

/-- The smooth absolute value is nonnegative. -/
theorem diffTurn_nonneg (hκ : 0 < κ) (x : ℝ) : 0 ≤ diffTurn κ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact mul_nonneg_of_nonpos_of_nonpos hx.le
      (signStep_neg_of_neg (div_neg_of_neg_of_pos hx hκ)).le
  · simp [diffTurn]
  · exact mul_nonneg hx.le (signStep_pos (div_pos hx hκ)).le

/-- The smooth absolute value is at most the absolute value. -/
theorem diffTurn_le_abs (κ x : ℝ) : diffTurn κ x ≤ |x| :=
  calc diffTurn κ x ≤ |x * signStep (x / κ)| := le_abs_self _
    _ = |x| * |signStep (x / κ)| := abs_mul _ _
    _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_signStep_le_one _) (abs_nonneg _)
    _ = |x| := mul_one _

/-- The smooth absolute value is the absolute value outside `(-κ, κ)`. -/
theorem diffTurn_of_le_abs (hκ : 0 < κ) (hx : κ ≤ |x|) : diffTurn κ x = |x| := by
  rcases le_abs'.1 hx with h | h
  · rw [diffTurn_of_le_neg hκ h, abs_of_nonpos (by linarith)]
  · rw [diffTurn_of_le hκ h, abs_of_nonneg (by linarith)]

/-- The switch is `0` on `(-∞, -5 κ]`. -/
theorem diffGate_of_le (hκ : 0 < κ) (hx : x ≤ -(5 * κ)) : diffGate κ x = 0 := by
  have h : x / κ ≤ -5 := (div_le_iff₀ hκ).2 (by linarith)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The switch is `1` on `[-4 κ, ∞)`. -/
theorem diffGate_of_ge (hκ : 0 < κ) (hx : -(4 * κ) ≤ x) : diffGate κ x = 1 := by
  have h : -4 ≤ x / κ := (le_div_iff₀ hκ).2 (by linarith)
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The switch is nonnegative. -/
theorem diffGate_nonneg (κ x : ℝ) : 0 ≤ diffGate κ x :=
  Real.smoothTransition.nonneg _

/-- The switch is at most `1`. -/
theorem diffGate_le_one (κ x : ℝ) : diffGate κ x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The step is `1` on `[3 κ, ∞)`. -/
theorem diffBend_of_ge (hκ : 0 < κ) (hx : 3 * κ ≤ x) : diffBend κ x = 1 :=
  signStep_of_one_le ((one_le_div₀ (by positivity)).2 hx)

/-- The step is `-1` on `(-∞, -3 κ]`. -/
theorem diffBend_of_le (hκ : 0 < κ) (hx : x ≤ -(3 * κ)) : diffBend κ x = -1 :=
  signStep_of_le_neg_one ((div_le_iff₀ (by positivity)).2 (by linarith))

/-- The step is linear on `[-3 κ / 2, 3 κ / 2]`. -/
theorem diffBend_of_abs_le (hκ : 0 < κ) (hx : |x| ≤ 3 * κ / 2) :
    diffBend κ x = x / (3 * κ) := by
  refine signStep_of_abs_le ?_
  rw [abs_div, abs_of_pos (by positivity : 0 < 3 * κ), div_le_iff₀ (by positivity)]
  linarith

/-- The step vanishes only at the origin. -/
theorem diffBend_eq_zero_iff (hκ : 0 < κ) : diffBend κ x = 0 ↔ x = 0 := by
  rw [diffBend, signStep_eq_zero_iff, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact fun h => Or.inl h

/-- The step is positive on the positive reals. -/
theorem diffBend_pos (hκ : 0 < κ) (hx : 0 < x) : 0 < diffBend κ x :=
  signStep_pos (div_pos hx (by positivity))

/-- The step takes its values in `[-1, 1]`. -/
theorem abs_diffBend_le_one (κ x : ℝ) : |diffBend κ x| ≤ 1 :=
  abs_signStep_le_one _

/-- The step is odd. -/
theorem diffBend_neg (κ x : ℝ) : diffBend κ (-x) = -diffBend κ x := by
  rw [diffBend, neg_div, signStep_neg, diffBend]

end Scale

/-- The first coordinate of the track of the difference: `u ↦ 16 κ - u` before `7 κ`, the
identity between `9 κ` and `1 - 9 κ`, and `u ↦ 2 - 16 κ - u` after `1 - 7 κ`. -/
def diffS (κ u : ℝ) : ℝ :=
  u + (diffTurn κ (u - 8 * κ) - (u - 8 * κ)) - (diffTurn κ (u - 1 + 8 * κ) + (u - 1 + 8 * κ))

/-- The second coordinate of the track of the difference: it leaves the graph of `f` lowered
by `η`, crosses the axis at `8 κ`, follows the axis lowered by `η`, and crosses the graph of `f`
at `1 - 8 κ`. -/
def diffY (f : ℝ → ℝ) (κ η u : ℝ) : ℝ :=
  -η * diffBend κ (u - 8 * κ) + (1 - diffGate κ (u - 8 * κ)) * (f (diffS κ u) - 2 * η) +
    diffGate κ (u - 1 + 8 * κ) *
      (f (diffS κ u - 1) - η * diffBend κ (u - 1 + 8 * κ) + η)

/-- The first coordinate of the track of the difference is smooth. -/
theorem contDiff_diffS (κ : ℝ) : ContDiff ℝ ∞ (diffS κ) := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => diffTurn κ (u - 8 * κ) :=
    (contDiff_diffTurn κ).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun u : ℝ => diffTurn κ (u - 1 + 8 * κ) :=
    (contDiff_diffTurn κ).comp ((contDiff_id.sub contDiff_const).add contDiff_const)
  unfold diffS
  fun_prop

/-- The second coordinate of the track of the difference is smooth. -/
theorem contDiff_diffY {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (κ η : ℝ) :
    ContDiff ℝ ∞ (diffY f κ η) := by
  have hE : ContDiff ℝ ∞ fun u : ℝ => u - 8 * κ := contDiff_id.sub contDiff_const
  have hW : ContDiff ℝ ∞ fun u : ℝ => u - 1 + 8 * κ :=
    (contDiff_id.sub contDiff_const).add contDiff_const
  have h1 : ContDiff ℝ ∞ fun u : ℝ => diffBend κ (u - 8 * κ) := (contDiff_diffBend κ).comp hE
  have h2 : ContDiff ℝ ∞ fun u : ℝ => diffGate κ (u - 8 * κ) := (contDiff_diffGate κ).comp hE
  have h3 : ContDiff ℝ ∞ fun u : ℝ => diffBend κ (u - 1 + 8 * κ) :=
    (contDiff_diffBend κ).comp hW
  have h4 : ContDiff ℝ ∞ fun u : ℝ => diffGate κ (u - 1 + 8 * κ) :=
    (contDiff_diffGate κ).comp hW
  have h5 : ContDiff ℝ ∞ fun u : ℝ => diffS κ u := contDiff_diffS κ
  unfold diffY
  fun_prop

section Region

variable {f : ℝ → ℝ} {κ η u : ℝ}

/-- Before `1 - 9 κ` the first coordinate turns round at `8 κ`. -/
theorem diffS_east (hκ : 0 < κ) (hu : u ≤ 1 - 9 * κ) :
    diffS κ u = 8 * κ + diffTurn κ (u - 8 * κ) := by
  rw [diffS, diffTurn_of_le_neg hκ (by linarith : u - 1 + 8 * κ ≤ -κ)]
  ring

/-- After `9 κ` the first coordinate turns round at `1 - 8 κ`. -/
theorem diffS_west (hκ : 0 < κ) (hu : 9 * κ ≤ u) :
    diffS κ u = 1 - 8 * κ - diffTurn κ (u - 1 + 8 * κ) := by
  rw [diffS, diffTurn_of_le hκ (by linarith : κ ≤ u - 8 * κ)]
  ring

/-- Before `7 κ` the first coordinate runs backwards. -/
theorem diffS_of_le (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) (hu : u ≤ 7 * κ) :
    diffS κ u = 16 * κ - u := by
  rw [diffS_east hκ (by linarith), diffTurn_of_le_neg hκ (by linarith)]
  ring

/-- Between `9 κ` and `1 - 9 κ` the first coordinate is the parameter. -/
theorem diffS_mid (hκ : 0 < κ) (h1 : 9 * κ ≤ u) (h2 : u ≤ 1 - 9 * κ) : diffS κ u = u := by
  rw [diffS_east hκ h2, diffTurn_of_le hκ (by linarith)]
  ring

/-- After `1 - 7 κ` the first coordinate runs backwards. -/
theorem diffS_of_ge (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) (hu : 1 - 7 * κ ≤ u) :
    diffS κ u = 2 - 16 * κ - u := by
  rw [diffS_west hκ (by linarith), diffTurn_of_le hκ (by linarith)]
  ring

/-- Before `1 - 13 κ` the second switch is off. -/
theorem diffY_east (hκ : 0 < κ) (hu : u ≤ 1 - 13 * κ) :
    diffY f κ η u = -η * diffBend κ (u - 8 * κ) +
      (1 - diffGate κ (u - 8 * κ)) * (f (diffS κ u) - 2 * η) := by
  rw [diffY, diffGate_of_le hκ (by linarith : u - 1 + 8 * κ ≤ -(5 * κ))]
  ring

/-- After `11 κ` the first switch is on and the first step is over. -/
theorem diffY_west (hκ : 0 < κ) (hu : 11 * κ ≤ u) :
    diffY f κ η u = -η + diffGate κ (u - 1 + 8 * κ) *
      (f (diffS κ u - 1) - η * diffBend κ (u - 1 + 8 * κ) + η) := by
  rw [diffY, diffBend_of_ge hκ (by linarith : 3 * κ ≤ u - 8 * κ),
    diffGate_of_ge hκ (by linarith : -(4 * κ) ≤ u - 8 * κ)]
  ring

/-- Before `3 κ` the curve is the graph of `f` lowered by `η`. -/
theorem diffY_of_le_three (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) (hu : u ≤ 3 * κ) :
    diffY f κ η u = f (diffS κ u) - η := by
  rw [diffY_east hκ (by linarith), diffBend_of_le hκ (by linarith),
    diffGate_of_le hκ (by linarith)]
  ring

/-- Before `4 κ` the second coordinate is a mean of `f - η` and `η`. -/
theorem diffY_of_le_four (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) (hu : u ≤ 4 * κ) :
    diffY f κ η u = η + (1 - diffGate κ (u - 8 * κ)) * (f (diffS κ u) - 2 * η) := by
  rw [diffY_east hκ (by linarith), diffBend_of_le hκ (by linarith)]
  ring

/-- Between `4 κ` and `1 - 13 κ` the second coordinate is the step from `η` to `-η`. -/
theorem diffY_mid_east (hκ : 0 < κ) (h1 : 4 * κ ≤ u) (h2 : u ≤ 1 - 13 * κ) :
    diffY f κ η u = -η * diffBend κ (u - 8 * κ) := by
  rw [diffY_east hκ h2, diffGate_of_ge hκ (by linarith)]
  ring

/-- Between `11 κ` and `1 - 13 κ` the second coordinate is `-η`. -/
theorem diffY_along (hκ : 0 < κ) (h1 : 11 * κ ≤ u) (h2 : u ≤ 1 - 13 * κ) :
    diffY f κ η u = -η := by
  rw [diffY_west hκ h1, diffGate_of_le hκ (by linarith)]
  ring

/-- Between `11 κ` and `1 - 11 κ` the second coordinate is a mean of `-η` and `f + η`. -/
theorem diffY_mid_west (hκ : 0 < κ) (h1 : 11 * κ ≤ u) (h2 : u ≤ 1 - 11 * κ) :
    diffY f κ η u = -η + diffGate κ (u - 1 + 8 * κ) * (f (diffS κ u - 1) + 2 * η) := by
  rw [diffY_west hκ h1, diffBend_of_le hκ (by linarith)]
  ring

/-- After `1 - 12 κ` the curve is the graph of `f` moved by the step from `η` to `-η`. -/
theorem diffY_of_ge (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) (hu : 1 - 12 * κ ≤ u) :
    diffY f κ η u = f (diffS κ u - 1) - η * diffBend κ (u - 1 + 8 * κ) := by
  rw [diffY_west hκ (by linarith), diffGate_of_ge hκ (by linarith)]
  ring

end Region


section Track

variable {f : ℝ → ℝ} {δ ρ η κ : ℝ}

/-- Two points with the same smooth absolute value both lie in `(-κ, κ)`, or have the same
absolute value, which is at least `κ`. -/
theorem diffTurn_eq (hκ : 0 < κ) {x y : ℝ} (h : diffTurn κ x = diffTurn κ y) :
    (|x| < κ ∧ |y| < κ) ∨ (κ ≤ |x| ∧ |x| = |y|) := by
  have hx' := diffTurn_le_abs κ x
  have hy' := diffTurn_le_abs κ y
  rcases lt_or_ge |x| κ with hx | hx <;> rcases lt_or_ge |y| κ with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · rw [diffTurn_of_le_abs hκ hy] at h
    linarith
  · rw [diffTurn_of_le_abs hκ hx] at h
    linarith
  · rw [diffTurn_of_le_abs hκ hx, diffTurn_of_le_abs hκ hy] at h
    exact Or.inr ⟨hx, h⟩

/-- In the first passage through the window the first coordinate stays in `[8 κ, δ)`. -/
theorem diffS_mem_east (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ) (hδ : 2 * δ < 1 / 2) {u : ℝ}
    (h1 : 2 * κ ≤ u) (h2 : u < δ) : 8 * κ ≤ diffS κ u ∧ diffS κ u < δ := by
  rw [diffS_east hκ (by linarith)]
  have h3 := diffTurn_nonneg hκ (u - 8 * κ)
  have h4 := diffTurn_le_abs κ (u - 8 * κ)
  have h5 : |u - 8 * κ| < δ - 8 * κ := abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith⟩

/-- In the second passage through the window the first coordinate stays in `(1 - δ, 1 - 8 κ]`. -/
theorem diffS_mem_west (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ) (hδ : 2 * δ < 1 / 2) {u : ℝ}
    (h1 : 1 - δ < u) (h2 : u ≤ 1 - 2 * κ) : -δ < diffS κ u - 1 ∧ diffS κ u - 1 ≤ -(8 * κ) := by
  rw [diffS_west hκ (by linarith)]
  have h3 := diffTurn_nonneg hκ (u - 1 + 8 * κ)
  have h4 := diffTurn_le_abs κ (u - 1 + 8 * κ)
  have h5 : |u - 1 + 8 * κ| < δ - 8 * κ := abs_lt.2 ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith⟩

/-- In the first passage through the window the curve stays below the graph of `f` lowered by
`η`. -/
theorem diffY_le_sub (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ) (hδ : 2 * δ < 1 / 2) (hη : 0 < η)
    (hE : ∀ s, 8 * κ ≤ s → s ≤ δ → 2 * η ≤ f s) {u : ℝ} (h1 : 2 * κ ≤ u) (h2 : u < δ) :
    diffY f κ η u ≤ f (diffS κ u) - η := by
  obtain ⟨h3, h4⟩ := diffS_mem_east hκ hκδ hδ h1 h2
  have hF := hE _ h3 h4.le
  rw [diffY_east hκ (by linarith)]
  have hB := (abs_le.1 (abs_diffBend_le_one κ (u - 8 * κ))).1
  nlinarith [mul_nonneg (diffGate_nonneg κ (u - 8 * κ)) (sub_nonneg.2 hF),
    mul_nonneg hη.le (by linarith : 0 ≤ 1 + diffBend κ (u - 8 * κ))]

/-- At the first turn the branch which arrives lies above the branch which leaves. -/
theorem diffY_lt_east (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ) (hδ : 2 * δ < 1 / 2) (hη : 0 < η)
    (hE : ∀ s, 8 * κ ≤ s → s ≤ δ → 2 * η ≤ f s) {p : ℝ} (h1 : κ ≤ p) (h2 : p ≤ 6 * κ) :
    diffY f κ η (8 * κ + p) < diffY f κ η (8 * κ - p) := by
  have hS : diffS κ (8 * κ - p) = 8 * κ + p := by
    rw [diffS_east hκ (by linarith), diffTurn_of_le_neg hκ (by linarith)]
    ring
  have hF := hE (8 * κ + p) (by linarith) (by linarith)
  rw [diffY_mid_east hκ (by linarith) (by linarith), diffY_east hκ (by linarith), hS,
    show 8 * κ + p - 8 * κ = p by ring, show 8 * κ - p - 8 * κ = -p by ring, diffBend_neg]
  nlinarith [mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (-p))) (sub_nonneg.2 hF),
    mul_pos hη (diffBend_pos hκ (lt_of_lt_of_le hκ h1))]

/-- At the second turn the branch which arrives lies above the branch which leaves. -/
theorem diffY_lt_west (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ) (hδ : 2 * δ < 1 / 2) (hη : 0 < η)
    (hW : ∀ s, -δ ≤ s → s ≤ -(8 * κ) → f s ≤ -(2 * η)) {p : ℝ} (h1 : κ ≤ p)
    (h2 : p ≤ 6 * κ) : diffY f κ η (1 - 8 * κ + p) < diffY f κ η (1 - 8 * κ - p) := by
  have hS1 : diffS κ (1 - 8 * κ + p) = 1 - 8 * κ - p := by
    rw [diffS_west hκ (by linarith), diffTurn_of_le hκ (by linarith)]
    ring
  have hS2 : diffS κ (1 - 8 * κ - p) = 1 - 8 * κ - p := by
    rw [diffS_west hκ (by linarith), diffTurn_of_le_neg hκ (by linarith)]
    ring
  have hF := hW (-(8 * κ) - p) (by linarith) (by linarith)
  rw [diffY_of_ge hκ (by linarith) (by linarith), diffY_west hκ (by linarith), hS1, hS2,
    show 1 - 8 * κ + p - 1 + 8 * κ = p by ring, show 1 - 8 * κ - p - 1 + 8 * κ = -p by ring,
    diffBend_neg, show 1 - 8 * κ - p - 1 = -(8 * κ) - p by ring]
  have hB := mul_pos hη (diffBend_pos hκ (lt_of_lt_of_le hκ h1))
  have hμ := diffGate_nonneg κ (-p)
  nlinarith [mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (-p)))
    (by linarith : 0 ≤ -f (-(8 * κ) - p) - 2 * η), mul_nonneg hμ hB.le,
    mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (-p))) hη.le]

/-- Before `7 κ` the first coordinate has slope `-1`. -/
theorem deriv_diffS_of_lt (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) {u : ℝ} (hu : u < 7 * κ) :
    deriv (diffS κ) u = -1 :=
  deriv_eq_of_eventually_affine (B := 16 * κ)
    (Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv => by
      rw [diffS_of_le hκ hκ' (le_of_lt hv)]
      ring)

/-- Between `9 κ` and `1 - 9 κ` the first coordinate has slope `1`. -/
theorem deriv_diffS_mid (hκ : 0 < κ) {u : ℝ} (h1 : 9 * κ < u) (h2 : u < 1 - 9 * κ) :
    deriv (diffS κ) u = 1 :=
  deriv_eq_of_eventually_affine (B := 0)
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun v hv => by
      rw [diffS_mid hκ hv.1.le hv.2.le]
      ring)

/-- After `1 - 7 κ` the first coordinate has slope `-1`. -/
theorem deriv_diffS_of_gt (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) {u : ℝ} (hu : 1 - 7 * κ < u) :
    deriv (diffS κ) u = -1 :=
  deriv_eq_of_eventually_affine (B := 2 - 16 * κ)
    (Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv => by
      rw [diffS_of_ge hκ hκ' (le_of_lt hv)]
      ring)

/-- Near `8 κ` the second coordinate has slope `-η / (3 κ)`. -/
theorem deriv_diffY_east (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) {u : ℝ} (h1 : 13 / 2 * κ < u)
    (h2 : u < 19 / 2 * κ) : deriv (diffY f κ η) u = -η / (3 * κ) :=
  deriv_eq_of_eventually_affine (B := 8 * η / 3)
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun v hv => by
      rw [diffY_mid_east hκ (by linarith [hv.1]) (by linarith [hv.2]),
        diffBend_of_abs_le hκ (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
      field_simp
      ring)

/-- Near `1 - 8 κ` the height of the curve above the graph of `f` has slope `-η / (3 κ)`. -/
theorem deriv_diffY_sub_west (hκ : 0 < κ) (hκ' : 32 * κ ≤ 1) {u : ℝ}
    (h1 : 1 - 19 / 2 * κ < u) (h2 : u < 1 - 13 / 2 * κ) :
    deriv (fun v => diffY f κ η v - f (diffS κ v - 1)) u = -η / (3 * κ) :=
  deriv_eq_of_eventually_affine (B := η * (1 - 8 * κ) / (3 * κ))
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun v hv => by
      rw [diffY_of_ge hκ hκ' (by linarith [hv.1]),
        diffBend_of_abs_le hκ (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
      field_simp
      ring)

/-- The coordinates `diffS`, `diffY` form a track of direction `-1`, when the window function
is at least `2 η` on `[8 κ, δ]`, at most `-2 η` on `[-δ, -8 κ]`, and small on `[-16 κ, 16 κ]`. -/
theorem isTrack_diff (hf : ContDiff ℝ ∞ f) (hκ : 0 < κ) (hκδ : 64 * κ ≤ δ)
    (hδ : 2 * δ < 1 / 2) (hη : 0 < η) (hηρ : η ≤ ρ / 4)
    (hs : ∀ s, |s| ≤ 16 * κ → |f s| < ρ / 4) (hE : ∀ s, 8 * κ ≤ s → s ≤ δ → 2 * η ≤ f s)
    (hW : ∀ s, -δ ≤ s → s ≤ -(8 * κ) → f s ≤ -(2 * η)) :
    IsTrack f δ ρ η (-1) (diffS κ) (diffY f κ η) (2 * κ) (1 - 2 * κ) (3 * δ / 4) := by
  have hκ' : 32 * κ ≤ 1 := by linarith
  have hSa : diffS κ (2 * κ) = 14 * κ := by
    rw [diffS_of_le hκ hκ' (by linarith)]
    ring
  have hSb : diffS κ (1 - 2 * κ) = 1 - 14 * κ := by
    rw [diffS_of_ge hκ hκ' (by linarith)]
    ring
  have hne : -η / (3 * κ) ≠ 0 := div_ne_zero (neg_ne_zero.2 hη.ne') (by positivity)
  refine
    { contDiff_S := contDiff_diffS κ
      contDiff_Y := contDiff_diffY hf κ η
      η_pos := hη
      η_lt := by linarith
      d_pos := by linarith
      d_lt := by linarith
      a_lt := by linarith
      lt_b := by linarith
      along := fun u hu => ⟨diffS_mid hκ (by linarith [hu.1]) (by linarith [hu.2]),
        diffY_along hκ (by linarith [hu.1]) (by linarith [hu.2])⟩
      near₀ := ?_
      near₁ := ?_
      thin₀ := ?_
      thin₁ := ?_
      regular := ?_
      leave := ?_
      enter := ?_
      inj₀ := ?_
      inj₁ := ?_
      inj₀₁ := ?_
      avoid₀ := ?_
      avoid₁ := ?_
      avoid := ?_
      cross₁ := ?_
      notMem₂ := ?_
      cross₂ := ?_ }
  · -- near₀
    rintro u ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := diffS_mem_east hκ hκδ hδ h1 (by linarith)
    exact abs_lt.2 ⟨by linarith, h4⟩
  · -- near₁
    rintro u ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := diffS_mem_west hκ hκδ hδ (by linarith) h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · -- thin₀
    rintro u ⟨h1, h2⟩
    rcases le_total u (4 * κ) with h | h
    · right
      obtain ⟨h3, h4⟩ := diffS_mem_east hκ hκδ hδ h1 (by linarith)
      have hF := hE _ h3 h4.le
      have hF' := (abs_lt.1 (hs (diffS κ u) (by
        rw [diffS_of_le hκ hκ' (by linarith), abs_of_nonneg (by linarith)]
        linarith))).2
      rw [diffY_of_le_four hκ hκ' h, abs_lt]
      constructor <;>
        nlinarith [mul_nonneg (diffGate_nonneg κ (u - 8 * κ)) (sub_nonneg.2 hF),
          mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (u - 8 * κ))) (sub_nonneg.2 hF)]
    · left
      rw [diffY_mid_east hκ h (by linarith), abs_mul, abs_neg, abs_of_pos hη]
      nlinarith [abs_diffBend_le_one κ (u - 8 * κ)]
  · -- thin₁
    rintro u ⟨h1, h2⟩
    rcases le_total u (1 - 12 * κ) with h | h
    · left
      rcases le_total u (1 - 13 * κ) with h' | h'
      · rw [diffY_along hκ (by linarith) h', abs_neg, abs_of_pos hη]
        linarith
      · have hF := hW (u - 1) (by linarith) (by linarith)
        have hF' := (abs_lt.1 (hs (u - 1) (by
          rw [abs_of_nonpos (by linarith)]
          linarith))).1
        rw [diffY_mid_west hκ (by linarith) (by linarith),
          diffS_mid hκ (by linarith) (by linarith), abs_lt]
        constructor <;>
          nlinarith [mul_nonneg (diffGate_nonneg κ (u - 1 + 8 * κ))
              (by linarith : 0 ≤ -f (u - 1) - 2 * η),
            mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (u - 1 + 8 * κ)))
              (by linarith : 0 ≤ -f (u - 1) - 2 * η)]
    · right
      rw [diffY_of_ge hκ hκ' h, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hη]
      nlinarith [abs_diffBend_le_one κ (u - 1 + 8 * κ)]
  · -- regular
    intro u _
    rcases lt_or_ge u (7 * κ) with h1 | h1
    · exact Or.inl (by rw [deriv_diffS_of_lt hκ hκ' h1]; norm_num)
    rcases lt_or_ge u (19 / 2 * κ) with h2 | h2
    · exact Or.inr (by rwa [deriv_diffY_east hκ hκ' (by linarith) h2])
    rcases lt_or_ge u (1 - 37 / 4 * κ) with h3 | h3
    · exact Or.inl (by rw [deriv_diffS_mid hκ (by linarith) (by linarith)]; norm_num)
    rcases lt_or_ge u (1 - 27 / 4 * κ) with h4 | h4
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have hd := deriv_diffY_sub_west (f := f) (η := η) hκ hκ'
        (show 1 - 19 / 2 * κ < u by linarith) (show u < 1 - 13 / 2 * κ by linarith)
      have hY : HasDerivAt (diffY f κ η) (deriv (diffY f κ η) u) u :=
        ((contDiff_diffY hf κ η).differentiable (by simp)).differentiableAt.hasDerivAt
      have hS : HasDerivAt (diffS κ) (deriv (diffS κ) u) u :=
        ((contDiff_diffS κ).differentiable (by simp)).differentiableAt.hasDerivAt
      have hf' : HasDerivAt f (deriv f (diffS κ u - 1)) (diffS κ u - 1) :=
        (hf.differentiable (by simp)).differentiableAt.hasDerivAt
      have hc := hY.sub (hf'.comp u (hS.sub_const 1))
      rw [hcon.1, hcon.2, mul_zero, sub_zero] at hc
      exact hne (hd.symm.trans hc.deriv)
    · exact Or.inl (by rw [deriv_diffS_of_gt hκ hκ' (by linarith)]; norm_num)
  · -- leave
    refine Filter.eventually_of_mem (Iio_mem_nhds (show 2 * κ < 3 * κ by linarith))
      fun u hu => ⟨?_, diffY_of_le_three hκ hκ' (le_of_lt hu)⟩
    rw [hSa, diffS_of_le hκ hκ' (by linarith [mem_Iio.1 hu])]
    ring
  · -- enter
    refine Filter.eventually_of_mem (Ioi_mem_nhds (show 1 - 3 * κ < 1 - 2 * κ by linarith))
      fun u hu => ⟨?_, ?_⟩
    · rw [hSb, diffS_of_ge hκ hκ' (by linarith [mem_Ioi.1 hu])]
      ring
    · rw [diffY_of_ge hκ hκ' (by linarith [mem_Ioi.1 hu]),
        diffBend_of_ge hκ (by linarith [mem_Ioi.1 hu])]
      ring
  · -- inj₀
    rintro u ⟨h1, h2⟩ u' ⟨h1', h2'⟩ hS hY
    rw [diffS_east hκ (by linarith), diffS_east hκ (by linarith)] at hS
    rcases diffTurn_eq hκ (add_left_cancel hS) with ⟨hx, hx'⟩ | ⟨hx, hxx'⟩
    · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      obtain ⟨hx1', hx2'⟩ := abs_lt.1 hx'
      rw [diffY_mid_east hκ (by linarith) (by linarith),
        diffBend_of_abs_le hκ (by linarith [hx.le]),
        diffY_mid_east hκ (by linarith) (by linarith),
        diffBend_of_abs_le hκ (by linarith [hx'.le])] at hY
      have h3 := (div_left_inj' (by positivity : (3 : ℝ) * κ ≠ 0)).1
        (mul_left_cancel₀ (neg_ne_zero.2 hη.ne') hY)
      linarith
    · rcases abs_eq_abs.1 hxx' with h | h
      · linarith
      · exfalso
        rcases le_abs'.1 hx with hx1 | hx1
        · have h3 := diffY_lt_east hκ hκδ hδ hη hE (p := u' - 8 * κ) (by linarith)
            (by linarith)
          rw [show 8 * κ + (u' - 8 * κ) = u' by ring,
            show 8 * κ - (u' - 8 * κ) = u by linarith] at h3
          linarith
        · have h3 := diffY_lt_east hκ hκδ hδ hη hE (p := u - 8 * κ) (by linarith)
            (by linarith)
          rw [show 8 * κ + (u - 8 * κ) = u by ring,
            show 8 * κ - (u - 8 * κ) = u' by linarith] at h3
          linarith
  · -- inj₁
    rintro u ⟨h1, h2⟩ u' ⟨h1', h2'⟩ hS hY
    have hT : diffTurn κ (u - 1 + 8 * κ) = diffTurn κ (u' - 1 + 8 * κ) := by
      rw [diffS_west hκ (by linarith), diffS_west hκ (by linarith)] at hS
      linarith
    rcases diffTurn_eq hκ hT with ⟨hx, hx'⟩ | ⟨hx, hxx'⟩
    · obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      obtain ⟨hx1', hx2'⟩ := abs_lt.1 hx'
      rw [diffY_of_ge hκ hκ' (by linarith), diffBend_of_abs_le hκ (by linarith [hx.le]),
        diffY_of_ge hκ hκ' (by linarith), diffBend_of_abs_le hκ (by linarith [hx'.le]),
        hS] at hY
      have h3 := (div_left_inj' (by positivity : (3 : ℝ) * κ ≠ 0)).1
        (mul_left_cancel₀ hη.ne' (sub_right_injective hY))
      linarith
    · rcases abs_eq_abs.1 hxx' with h | h
      · linarith
      · exfalso
        rcases le_abs'.1 hx with hx1 | hx1
        · have h3 := diffY_lt_west hκ hκδ hδ hη hW (p := u' - 1 + 8 * κ) (by linarith)
            (by linarith)
          rw [show 1 - 8 * κ + (u' - 1 + 8 * κ) = u' by ring,
            show 1 - 8 * κ - (u' - 1 + 8 * κ) = u by linarith] at h3
          linarith
        · have h3 := diffY_lt_west hκ hκδ hδ hη hW (p := u - 1 + 8 * κ) (by linarith)
            (by linarith)
          rw [show 1 - 8 * κ + (u - 1 + 8 * κ) = u by ring,
            show 1 - 8 * κ - (u - 1 + 8 * κ) = u' by linarith] at h3
          linarith
  · -- inj₀₁
    rintro u ⟨h1, h2⟩ u' ⟨h1', h2'⟩ hS
    have h3 := (diffS_mem_east hκ hκδ hδ h1 h2).1
    have h4 := (diffS_mem_west hκ hκδ hδ h1' h2'.le).2
    linarith
  · -- avoid₀
    rintro u ⟨h1, h2⟩ h
    rw [hSa, hSb] at h
    have h3 := (diffS_mem_east hκ hκδ hδ h1 h2).1
    have h4 : 14 * κ < diffS κ u := by rcases h with h | h <;> linarith
    have h5 : 14 * κ < u := by
      by_contra hu
      rw [not_lt] at hu
      have h6 := diffTurn_le_abs κ (u - 8 * κ)
      have h7 : |u - 8 * κ| ≤ 6 * κ := abs_le.2 ⟨by linarith, by linarith⟩
      rw [diffS_east hκ (by linarith)] at h4
      linarith
    rw [diffY_along hκ (by linarith) (by linarith), diffS_mid hκ (by linarith) (by linarith)]
    have h6 := hE u (by linarith) h2.le
    intro h7
    linarith
  · -- avoid₁
    rintro u ⟨h1, h2⟩ h
    rw [hSa, hSb] at h
    have h3 := (diffS_mem_west hκ hκδ hδ h1 h2.le).2
    have h4 : diffS κ u ≤ 1 - 14 * κ := by rcases h with h | h <;> linarith
    have h5 : u ≤ 1 - 14 * κ := by
      by_contra hu
      rw [not_le] at hu
      have h6 := diffTurn_le_abs κ (u - 1 + 8 * κ)
      have h7 : |u - 1 + 8 * κ| < 6 * κ := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [diffS_west hκ (by linarith)] at h4
      linarith
    rw [diffY_along hκ (by linarith) (by linarith), diffS_mid hκ (by linarith) (by linarith)]
    have h6 := hW (u - 1) (by linarith) (by linarith)
    intro h7
    linarith
  · -- avoid
    intro s hs' h
    rw [hSa, hSb] at h
    obtain ⟨h1, h2⟩ := abs_lt.1 hs'
    rcases h with h | h
    · have h3 := hW s h1.le (by linarith)
      intro h4
      linarith
    · have h3 := hE s (by linarith) h2.le
      intro h4
      linarith
  · -- cross₁
    refine ⟨8 * κ, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [diffY_mid_east hκ (by linarith) (by linarith), sub_self,
        (diffBend_eq_zero_iff hκ).2 rfl, mul_zero]
    · rwa [deriv_diffY_east hκ hκ' (by linarith) (by linarith)]
    · rintro u ⟨h1, h2⟩ hY
      rcases le_total u (4 * κ) with h | h
      · exfalso
        obtain ⟨h3, h4⟩ := diffS_mem_east hκ hκδ hδ h1 (by linarith)
        have hF := hE _ h3 h4.le
        rw [diffY_of_le_four hκ hκ' h] at hY
        nlinarith [mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (u - 8 * κ))) (sub_nonneg.2 hF)]
      rcases le_total u (1 - 13 * κ) with h' | h'
      · rw [diffY_mid_east hκ h h', neg_mul, neg_eq_zero] at hY
        have h3 := (diffBend_eq_zero_iff hκ).1 ((mul_eq_zero.1 hY).resolve_left hη.ne')
        linarith
      · exfalso
        obtain ⟨h3, h4⟩ := diffS_mem_west hκ hκδ hδ (by linarith) h2.le
        have hF := hW _ h3.le h4
        rw [diffY_west hκ (by linarith)] at hY
        have hB := (abs_le.1 (abs_diffBend_le_one κ (u - 1 + 8 * κ))).1
        have h5 : f (diffS κ u - 1) - η * diffBend κ (u - 1 + 8 * κ) + η ≤ 0 := by
          nlinarith [mul_nonneg hη.le (by linarith : 0 ≤ 1 + diffBend κ (u - 1 + 8 * κ))]
        nlinarith [mul_nonneg (diffGate_nonneg κ (u - 1 + 8 * κ)) (neg_nonneg.2 h5)]
  · -- notMem₂
    rintro u ⟨h1, h2⟩ h
    have h3 := diffY_le_sub hκ hκδ hδ hη hE h1 h2
    linarith
  · -- cross₂
    refine ⟨1 - 8 * κ, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · rw [diffY_of_ge hκ hκ' (by linarith), show 1 - 8 * κ - 1 + 8 * κ = 0 by ring,
        (diffBend_eq_zero_iff hκ).2 rfl, mul_zero, sub_zero]
    · rwa [deriv_diffY_sub_west hκ hκ' (by linarith) (by linarith)]
    · rintro u ⟨h1, h2⟩ hY
      rcases le_total u (1 - 12 * κ) with h | h
      · exfalso
        have hF := hW (u - 1) (by linarith) (by linarith)
        rw [diffY_mid_west hκ (by linarith) (by linarith),
          diffS_mid hκ (by linarith) (by linarith)] at hY
        nlinarith [mul_nonneg (sub_nonneg.2 (diffGate_le_one κ (u - 1 + 8 * κ)))
          (by linarith : 0 ≤ -f (u - 1) - 2 * η)]
      · rw [diffY_of_ge hκ hκ' h] at hY
        have h3 : η * diffBend κ (u - 1 + 8 * κ) = 0 := by linarith
        have h4 := (diffBend_eq_zero_iff hκ).1 ((mul_eq_zero.1 h3).resolve_left hη.ne')
        linarith

end Track

/-- **The track of the difference.**  For a smooth window function `f` vanishing at `0`,
negative on `(-2 δ, 0)` and positive on `(0, 2 δ)`, and any tube radius `ρ`, there is a track of
direction `-1`: coordinates of a closed curve which runs forwards along the first curve and
backwards along the second. -/
theorem exists_isTrack_neg_one {f : ℝ → ℝ} {δ ρ : ℝ} (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ)
    (hδ' : 2 * δ < 1 / 2) (hρ : 0 < ρ) (h0 : f 0 = 0)
    (hneg : ∀ s, -(2 * δ) < s → s < 0 → f s < 0) (hpos : ∀ s, 0 < s → s < 2 * δ → 0 < f s) :
    ∃ (η : ℝ) (S Y : ℝ → ℝ) (a b d : ℝ), IsTrack f δ ρ η (-1) S Y a b d := by
  obtain ⟨r, hr, hfr⟩ : ∃ r > 0, ∀ s, |s| < r → |f s| < ρ / 4 := by
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt (ρ / 4)
      (by positivity)
    refine ⟨r, hr, fun s hs => ?_⟩
    have h1 : dist (f s) (f 0) < ρ / 4 := h (by simpa [Real.dist_eq] using hs)
    simpa [Real.dist_eq, h0] using h1
  obtain ⟨κ, hκ, hκr, hκδ⟩ : ∃ κ > 0, 32 * κ ≤ r ∧ 64 * κ ≤ δ :=
    ⟨min (r / 32) (δ / 64), lt_min (by positivity) (by positivity),
      by linarith [min_le_left (r / 32) (δ / 64)], by linarith [min_le_right (r / 32) (δ / 64)]⟩
  obtain ⟨x₁, hx₁, hmin₁⟩ := (isCompact_Icc (a := 8 * κ) (b := δ)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hf.continuous.continuousOn
  obtain ⟨x₂, hx₂, hmin₂⟩ := (isCompact_Icc (a := -δ) (b := -(8 * κ))).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hf.continuous.neg.continuousOn
  have hm₁ : 0 < f x₁ := hpos x₁ (by linarith [hx₁.1]) (by linarith [hx₁.2])
  have hm₂ : 0 < -f x₂ := by
    linarith [hneg x₂ (by linarith [hx₂.1]) (by linarith [hx₂.2])]
  have hη : 0 < min (ρ / 4) (min (f x₁) (-f x₂) / 2) :=
    lt_min (by positivity) (half_pos (lt_min hm₁ hm₂))
  have hη' := min_le_right (ρ / 4) (min (f x₁) (-f x₂) / 2)
  refine ⟨_, diffS κ, diffY f κ _, 2 * κ, 1 - 2 * κ, 3 * δ / 4,
    isTrack_diff hf hκ hκδ hδ' hη (min_le_left _ _) (fun s hs => hfr s (by linarith)) ?_ ?_⟩
  · intro s h1 h2
    have h3 := isMinOn_iff.1 hmin₁ s ⟨h1, h2⟩
    linarith [min_le_left (f x₁) (-f x₂)]
  · intro s h1 h2
    have h3 : -f x₂ ≤ -f s := isMinOn_iff.1 hmin₂ s ⟨h1, h2⟩
    linarith [min_le_right (f x₁) (-f x₂)]

end Skein.Punctured
