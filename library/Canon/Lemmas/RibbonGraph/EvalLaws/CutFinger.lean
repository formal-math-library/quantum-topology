/-
The finger of a cut coupon with one ribbon on each base, as a plane curve, and its retraction.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupCurve
import Canon.Lemmas.RibbonGraph.EvalLaws.CutTilt

/-!
# The finger and its retraction

When a coupon with one ribbon on its bottom base and one on its top base is cut out of a
diagram, and the two feet of its tail are joined by a hairpin, the two continuations form, in
the chart of the coupon, one plane curve, the finger: up the column `x` of the ribbon of the
bottom base, a turn, down the column `p` of the band, a hairpin at the height `b`, which is a
cup between the two columns (`RibbonGraphB.cupShift`, `RibbonGraphB.cupRise`), up the column
`p'` of the band, a shift to the column `x'` of the ribbon of the top base, and up that
column.

* `RibbonGraphB.fingerCurve`: the finger, run at unit speed.
* `RibbonGraphB.fingerStart`: the finger, run so that before the height `σ₁` and after the
  height `σ₂` the parameter is the height.
* `RibbonGraphB.fingerFamily`: a smooth family of plane curves from the finger to the curve that
  runs up the column `x`, shifts to the column `x'` between the heights `1 / 3` and `2 / 3`, and
  runs up the column `x'`. The curves of the family are injective with nowhere vanishing
  velocity, and the family is fixed below the height `σ₁` and above the height `2 / 3`.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- The first coordinate of a differentiable plane curve is differentiable. -/
theorem hasDerivAt_fst_of_hasDerivAt {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).1) v.1 t := by
  have := h.hasFDerivAt.fst.hasDerivAt
  simpa using this

/-- The second coordinate of a differentiable plane curve is differentiable. -/
theorem hasDerivAt_snd_of_hasDerivAt {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => (f s).2) v.2 t := by
  have := h.hasFDerivAt.snd.hasDerivAt
  simpa using this

/-! ### The hairpin -/

/-- The horizontal progress of the hairpin between two columns at the distance `Δ`: it is `0`
before the time `-d₂` and `Δ` after the time `d₂`. -/
def hairpinShift (d₂ Δ θ : ℝ) : ℝ :=
  Δ / 2 + cupShift d₂ (Δ / 2) θ

/-- The horizontal progress `hairpinShift d₂ Δ` of the hairpin is a smooth function of the time. -/
theorem contDiff_hairpinShift (d₂ Δ : ℝ) : ContDiff ℝ ∞ (hairpinShift d₂ Δ) :=
  contDiff_const.add (contDiff_cupShift d₂ (Δ / 2))

/-- For `0 < d₂` the horizontal progress of the hairpin is `0` before the time `-d₂`. -/
theorem hairpinShift_of_le {d₂ Δ θ : ℝ} (hd : 0 < d₂) (hθ : θ ≤ -d₂) :
    hairpinShift d₂ Δ θ = 0 := by
  rw [hairpinShift, cupShift_of_le hd hθ]
  ring

/-- For `0 < d₂` the horizontal progress of the hairpin is `Δ` after the time `d₂`. -/
theorem hairpinShift_of_ge {d₂ Δ θ : ℝ} (hd : 0 < d₂) (hθ : d₂ ≤ θ) :
    hairpinShift d₂ Δ θ = Δ := by
  rw [hairpinShift, cupShift_of_ge hd hθ]
  ring

/-- If `0 < d₂` and `d₂ ≤ Δ / 2`, the horizontal progress of the hairpin is a monotone function of
the time. -/
theorem monotone_hairpinShift {d₂ Δ : ℝ} (hd : 0 < d₂) (hΔ : d₂ ≤ Δ / 2) :
    Monotone (hairpinShift d₂ Δ) := fun _ _ h =>
  add_le_add_right (monotone_cupShift hd hΔ h) _

/-- If `0 < d₂` and `d₂ ≤ Δ / 2`, the hairpin has made more horizontal progress at every positive
time than at every negative time. -/
theorem hairpinShift_lt {d₂ Δ θ θ' : ℝ} (hd : 0 < d₂) (hΔ : d₂ ≤ Δ / 2) (hθ : θ < 0)
    (hθ' : 0 < θ') : hairpinShift d₂ Δ θ < hairpinShift d₂ Δ θ' := by
  have h1 := cupShift_neg hd hΔ hθ
  have h2 := cupShift_pos hd hΔ hθ'
  simp only [hairpinShift]
  linarith

/-- If `0 < d₂` and `d₂ ≤ Δ / 2`, the horizontal progress of the hairpin is between `0` and `Δ`. -/
theorem hairpinShift_mem {d₂ Δ : ℝ} (hd : 0 < d₂) (hΔ : d₂ ≤ Δ / 2) (θ : ℝ) :
    0 ≤ hairpinShift d₂ Δ θ ∧ hairpinShift d₂ Δ θ ≤ Δ := by
  have h1 := le_cupShift hd hΔ θ
  have h2 := cupShift_le hd hΔ θ
  simp only [hairpinShift]
  constructor <;> linarith

/-- If `0 < d₂` and `d₂ ≤ Δ / 2`, the derivative of the horizontal progress of the hairpin is
nonnegative at every time. -/
theorem deriv_hairpinShift_nonneg {d₂ Δ : ℝ} (hd : 0 < d₂) (hΔ : d₂ ≤ Δ / 2) (θ : ℝ) :
    0 ≤ deriv (hairpinShift d₂ Δ) θ :=
  (monotone_hairpinShift hd hΔ).deriv_nonneg

/-- For `0 < d₂` the hairpin moves to the right at unit speed at the time `0`: the derivative of
`hairpinShift d₂ Δ` at `0` is `1`. -/
theorem deriv_hairpinShift_zero {d₂ : ℝ} (hd : 0 < d₂) (Δ : ℝ) :
    deriv (hairpinShift d₂ Δ) 0 = 1 := by
  have h := (hasDerivAt_cupShift (θ := 0) hd (Δ / 2) (by simpa using half_pos hd)).const_add
    (Δ / 2)
  exact h.deriv

/-! ### The finger at unit speed -/

/-- The height of the finger at the time `τ`: it rises at unit speed, turns between the heights
`h - d` and `h`, falls to the height `b` of the hairpin, which it reaches at the time
`2 * h - b`, and rises again at unit speed. -/
def fingerHeight (d h d₂ b τ : ℝ) : ℝ :=
  h - (τ - h) * (2 * smoothStep (-d) d (τ - h) - 1) +
    2 * (τ - (2 * h - b)) * smoothStep (-d₂) d₂ (τ - (2 * h - b))

/-- The finger, run at unit speed on its columns: up the column `x`, a turn of size `d` below
the height `h`, down the column `p`, a hairpin of size `d₂` above the height `b`, up the column
`p'`, a shift to the column `x'` between the heights `1 / 3` and `2 / 3`, and up the
column `x'`. -/
def fingerCurve (d x p h d₂ p' b x' τ : ℝ) : ℝ × ℝ :=
  (x + (p - x) * smoothStep (-d) d (τ - h) +
      hairpinShift d₂ (p' - p) (τ - (2 * h - b)) +
      (x' - p') * smoothStep (1 / 3) (2 / 3) (fingerHeight d h d₂ b τ),
    fingerHeight d h d₂ b τ)

/-- The numbers of a finger: the turn lies below the height `1 / 3` and above the height `0`,
the hairpin lies below the height `0` and is at most as large as half the distance of its
columns, and the columns `x`, `p`, `p'` follow each other from left to right. -/
structure IsFinger (d x p h d₂ p' b : ℝ) : Prop where
  d_pos : 0 < d
  d_lt : d < h
  h_lt : h < 1 / 3
  d₂_pos : 0 < d₂
  hairpin_neg : b + d₂ < 0
  x_lt : x < p
  p_lt : p < p'
  d₂_le : d₂ ≤ (p' - p) / 2

variable {d x p h d₂ p' b x' τ : ℝ}

/-- The second coordinate of the finger `fingerCurve d x p h d₂ p' b x'` at the time `τ` is its
height `fingerHeight d h d₂ b τ`. -/
theorem fingerCurve_snd (d x p h d₂ p' b x' τ : ℝ) :
    (fingerCurve d x p h d₂ p' b x' τ).2 = fingerHeight d h d₂ b τ := rfl

/-- Before the hairpin the height of the finger is the height of the turn. -/
theorem fingerHeight_of_le (hF : IsFinger d x p h d₂ p' b) (hτ : τ ≤ 2 * h - b - d₂) :
    fingerHeight d h d₂ b τ = (turnCurve d x p h τ).2 := by
  have h0 : smoothStep (-d₂) d₂ (τ - (2 * h - b)) = 0 :=
    smoothStep_of_le (by linarith [hF.d₂_pos]) (by linarith)
  simp only [fingerHeight, turnCurve, h0, mul_zero, add_zero]

/-- After the turn the height of the finger is the height of the hairpin. -/
theorem fingerHeight_of_ge (hF : IsFinger d x p h d₂ p' b) (hτ : h + d ≤ τ) :
    fingerHeight d h d₂ b τ = b - (turnCurve d₂ x p 0 (τ - (2 * h - b))).2 := by
  have h1 : smoothStep (-d) d (τ - h) = 1 :=
    smoothStep_of_ge (by linarith [hF.d_pos]) (by linarith)
  simp only [fingerHeight, turnCurve, h1, sub_zero]
  ring

/-- The height of the finger is at most `h` until the bottom of the hairpin. -/
theorem fingerHeight_le (hF : IsFinger d x p h d₂ p' b) (hτ : τ ≤ 2 * h - b) :
    fingerHeight d h d₂ b τ ≤ h := by
  rcases le_or_gt τ (2 * h - b - d₂) with h1 | h1
  · rw [fingerHeight_of_le hF h1]
    exact turnCurve_snd_le hF.d_pos
  · rw [fingerHeight_of_ge (x := x) (p := p) hF (by linarith [hF.hairpin_neg, hF.d_lt])]
    have h2 := le_turnCurve_snd (x := x) (p := p) (h := 0) (τ := τ - (2 * h - b)) hF.d₂_pos
    have h3 : |τ - (2 * h - b) - 0| ≤ d₂ := by
      rw [sub_zero, abs_le]
      constructor <;> linarith
    linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos]

/-- The height of the finger is at least `b` after the turn. -/
theorem le_fingerHeight (hF : IsFinger d x p h d₂ p' b) (hτ : h + d ≤ τ) :
    b ≤ fingerHeight d h d₂ b τ := by
  rw [fingerHeight_of_ge (x := x) (p := p) hF hτ]
  have := turnCurve_snd_le (x := x) (p := p) (h := 0) (τ := τ - (2 * h - b)) hF.d₂_pos
  linarith

/-- After the bottom of the hairpin the finger rises by at most the time that has passed. -/
theorem fingerHeight_le_sub (hF : IsFinger d x p h d₂ p' b) (hτ : 2 * h - b ≤ τ) :
    fingerHeight d h d₂ b τ ≤ τ - 2 * (h - b) := by
  rw [fingerHeight_of_ge (x := x) (p := p) hF (by linarith [hF.hairpin_neg, hF.d_lt, hF.d₂_pos])]
  have h2 := le_turnCurve_snd (x := x) (p := p) (h := 0) (τ := τ - (2 * h - b)) hF.d₂_pos
  rw [sub_zero, abs_of_nonneg (by linarith)] at h2
  linarith

/-- Before the hairpin the finger is the turn. -/
theorem fingerCurve_of_le (hF : IsFinger d x p h d₂ p' b) (x' : ℝ)
    (hτ : τ ≤ 2 * h - b - d₂) : fingerCurve d x p h d₂ p' b x' τ = turnCurve d x p h τ := by
  have h0 : hairpinShift d₂ (p' - p) (τ - (2 * h - b)) = 0 :=
    hairpinShift_of_le hF.d₂_pos (by linarith)
  have h3 : smoothStep (1 / 3) (2 / 3) (fingerHeight d h d₂ b τ) = 0 :=
    smoothStep_of_le (by norm_num)
      (by linarith [fingerHeight_le hF (show τ ≤ 2 * h - b by linarith [hF.d₂_pos]), hF.h_lt])
  refine Prod.ext ?_ (fingerHeight_of_le hF hτ)
  simp only [fingerCurve, h0, h3, mul_zero, add_zero, turnCurve]

/-- After the hairpin the finger is the shift, run upwards. -/
theorem fingerCurve_of_ge (hF : IsFinger d x p h d₂ p' b) (x' : ℝ)
    (hτ : 2 * h - b + d₂ ≤ τ) :
    fingerCurve d x p h d₂ p' b x' τ = shiftCurve x' p' (1 + 2 * (h - b) - τ) := by
  have h1 : smoothStep (-d) d (τ - h) = 1 :=
    smoothStep_of_ge (by linarith [hF.d_pos])
      (by linarith [hF.hairpin_neg, hF.d_lt, hF.d₂_pos])
  have h2 : smoothStep (-d₂) d₂ (τ - (2 * h - b)) = 1 :=
    smoothStep_of_ge (by linarith [hF.d₂_pos]) (by linarith)
  have h2' : hairpinShift d₂ (p' - p) (τ - (2 * h - b)) = p' - p :=
    hairpinShift_of_ge hF.d₂_pos (by linarith)
  have hh : fingerHeight d h d₂ b τ = τ - 2 * (h - b) := by
    simp only [fingerHeight, h1, h2]
    ring
  simp only [fingerCurve, shiftCurve, hh, h1, h2', Prod.mk.injEq]
  constructor
  · have e : 1 - (1 + 2 * (h - b) - τ) = τ - 2 * (h - b) := by ring
    rw [e]
    ring
  · ring

/-- The height `fingerHeight d h d₂ b` of the finger is a smooth function of the time. -/
theorem contDiff_fingerHeight (d h d₂ b : ℝ) : ContDiff ℝ ∞ (fingerHeight d h d₂ b) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => smoothStep (-d) d (τ - h) :=
    (contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => smoothStep (-d₂) d₂ (τ - (2 * h - b)) :=
    (contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)
  unfold fingerHeight
  exact (contDiff_const.sub ((contDiff_id.sub contDiff_const).mul
    ((contDiff_const.mul h1).sub contDiff_const))).add
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul h2)

/-- The finger `fingerCurve d x p h d₂ p' b x'` is a smooth plane curve. -/
theorem contDiff_fingerCurve (d x p h d₂ p' b x' : ℝ) :
    ContDiff ℝ ∞ (fingerCurve d x p h d₂ p' b x') := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => smoothStep (-d) d (τ - h) :=
    (contDiff_smoothStep _ _).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => hairpinShift d₂ (p' - p) (τ - (2 * h - b)) :=
    (contDiff_hairpinShift _ _).comp (contDiff_id.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun τ : ℝ => smoothStep (1 / 3) (2 / 3) (fingerHeight d h d₂ b τ) :=
    (contDiff_smoothStep _ _).comp (contDiff_fingerHeight d h d₂ b)
  unfold fingerCurve
  exact (((contDiff_const.add (contDiff_const.mul h1)).add h2).add
    (contDiff_const.mul h3)).prodMk (contDiff_fingerHeight d h d₂ b)

/-! ### The height of the finger rises, falls and rises -/

/-- The finger rises until the middle of the turn. -/
theorem fingerHeight_lt_of_le (hF : IsFinger d x p h d₂ p' b) {τ τ' : ℝ} (h1 : τ < τ')
    (h2 : τ' ≤ h) : fingerHeight d h d₂ b τ < fingerHeight d h d₂ b τ' := by
  have e : h ≤ 2 * h - b - d₂ := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos]
  rw [fingerHeight_of_le (x := x) (p := p) hF (by linarith),
    fingerHeight_of_le (x := x) (p := p) hF (by linarith)]
  exact turnCurve_snd_lt_of_le hF.d_pos h1 h2

/-- The finger falls from the middle of the turn to the bottom of the hairpin. -/
theorem fingerHeight_lt_of_mem (hF : IsFinger d x p h d₂ p' b) {τ τ' : ℝ} (h1 : τ < τ')
    (h2 : h ≤ τ) (h3 : τ' ≤ 2 * h - b) :
    fingerHeight d h d₂ b τ' < fingerHeight d h d₂ b τ := by
  have e : h + d < 2 * h - b - d₂ := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos]
  -- the two descriptions of the height
  have k1 : ∀ t t' : ℝ, t < t' → h ≤ t → t' ≤ 2 * h - b - d₂ →
      fingerHeight d h d₂ b t' < fingerHeight d h d₂ b t := by
    intro t t' hlt ht ht'
    rw [fingerHeight_of_le (x := x) (p := p) hF ht',
      fingerHeight_of_le (x := x) (p := p) hF (by linarith)]
    exact turnCurve_snd_lt_of_ge hF.d_pos hlt ht
  have k2 : ∀ t t' : ℝ, t < t' → h + d ≤ t → t' ≤ 2 * h - b →
      fingerHeight d h d₂ b t' < fingerHeight d h d₂ b t := by
    intro t t' hlt ht ht'
    rw [fingerHeight_of_ge (x := x) (p := p) hF ht,
      fingerHeight_of_ge (x := x) (p := p) hF (by linarith)]
    have := turnCurve_snd_lt_of_le (x := x) (p := p) (h := 0) hF.d₂_pos
      (show t - (2 * h - b) < t' - (2 * h - b) by linarith) (by linarith)
    linarith
  rcases le_or_gt τ' (2 * h - b - d₂) with h4 | h4
  · exact k1 τ τ' h1 h2 h4
  · rcases le_or_gt (h + d) τ with h5 | h5
    · exact k2 τ τ' h1 h5 h3
    · exact (k2 (h + d) τ' (by linarith) le_rfl h3).trans (k1 τ (h + d) h5 h2 e.le)

/-- The finger rises after the bottom of the hairpin. -/
theorem fingerHeight_lt_of_ge (hF : IsFinger d x p h d₂ p' b) {τ τ' : ℝ} (h1 : τ < τ')
    (h2 : 2 * h - b ≤ τ) : fingerHeight d h d₂ b τ < fingerHeight d h d₂ b τ' := by
  have e : h + d < 2 * h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  rw [fingerHeight_of_ge (x := x) (p := p) hF (by linarith),
    fingerHeight_of_ge (x := x) (p := p) hF (by linarith)]
  have := turnCurve_snd_lt_of_ge (x := x) (p := p) (h := 0) hF.d₂_pos
    (show τ - (2 * h - b) < τ' - (2 * h - b) by linarith) (by linarith)
  linarith

/-! ### The finger in tilted coordinates -/

/-- Below the height `1 / 3` the first coordinate of the finger is not affected by the shift. -/
theorem fingerCurve_fst_of_le (x p p' x' : ℝ) (hη : fingerHeight d h d₂ b τ ≤ 1 / 3) :
    (fingerCurve d x p h d₂ p' b x' τ).1 = x + (p - x) * smoothStep (-d) d (τ - h) +
      hairpinShift d₂ (p' - p) (τ - (2 * h - b)) := by
  have h3 : smoothStep (1 / 3) (2 / 3) (fingerHeight d h d₂ b τ) = 0 :=
    smoothStep_of_le (by norm_num) hη
  simp only [fingerCurve, h3, mul_zero, add_zero]

/-- **The finger never goes weakly to the left and down in tilted coordinates**: of two points
of the finger, the later one is higher, or it lies further to the right in the coordinate
`q₁ - ε * q₂`. -/
theorem fingerCurve_tilt (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ} (hε : 0 < ε)
    {τ τ' : ℝ} (hlt : τ < τ') :
    (fingerCurve d x p h d₂ p' b x' τ).1 - ε * fingerHeight d h d₂ b τ <
        (fingerCurve d x p h d₂ p' b x' τ').1 - ε * fingerHeight d h d₂ b τ' ∨
      fingerHeight d h d₂ b τ < fingerHeight d h d₂ b τ' := by
  by_contra hc
  push Not at hc
  obtain ⟨hX, hη⟩ := hc
  rcases le_or_gt τ' h with h1 | h1
  · exact absurd (fingerHeight_lt_of_le hF hlt h1) (not_lt.2 hη)
  rcases le_or_gt (2 * h - b) τ with h2 | h2
  · exact absurd (fingerHeight_lt_of_ge hF hlt h2) (not_lt.2 hη)
  have hle := fingerHeight_le hF h2.le
  rw [fingerCurve_fst_of_le x p p' x' (show fingerHeight d h d₂ b τ ≤ 1 / 3 by
      linarith [hF.h_lt]),
    fingerCurve_fst_of_le x p p' x' (show fingerHeight d h d₂ b τ' ≤ 1 / 3 by
      linarith [hF.h_lt])] at hX
  have hd : -d < d := by linarith [hF.d_pos]
  have m1 := monotone_smoothStep hd (show τ - h ≤ τ' - h by linarith)
  have m2 := monotone_hairpinShift (Δ := p' - p) hF.d₂_pos hF.d₂_le
    (show τ - (2 * h - b) ≤ τ' - (2 * h - b) by linarith)
  have hp1 : 0 < p - x := by linarith [hF.x_lt]
  rcases lt_or_ge τ h with h3 | h3
  · have s1 := smoothStep_lt_half_of_neg hF.d_pos (show τ - h < 0 by linarith)
    have s2 := half_lt_smoothStep_of_pos hF.d_pos (show 0 < τ' - h by linarith)
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 hη), mul_pos hp1 (sub_pos.2 (s1.trans s2))]
  · rcases le_or_gt τ' (2 * h - b) with h4 | h4
    · have := fingerHeight_lt_of_mem hF hlt h3 h4
      nlinarith [mul_pos hε (sub_pos.2 this), mul_nonneg hp1.le (sub_nonneg.2 m1)]
    · have s12 := hairpinShift_lt (Δ := p' - p) hF.d₂_pos hF.d₂_le
        (show τ - (2 * h - b) < 0 by linarith) (show 0 < τ' - (2 * h - b) by linarith)
      nlinarith [mul_nonneg hε.le (sub_nonneg.2 hη), mul_nonneg hp1.le (sub_nonneg.2 m1)]

/-- After the turn the height of the finger is given by the hairpin alone. -/
theorem fingerHeight_of_ge' (hF : IsFinger d x p h d₂ p' b) (hτ : h + d ≤ τ) :
    fingerHeight d h d₂ b τ =
      b + (τ - (2 * h - b)) * (2 * smoothStep (-d₂) d₂ (τ - (2 * h - b)) - 1) := by
  have h1 : smoothStep (-d) d (τ - h) = 1 :=
    smoothStep_of_ge (by linarith [hF.d_pos]) (by linarith)
  simp only [fingerHeight, h1]
  ring

/-- **The velocity of the finger**: at every time the finger rises, or it moves to the right in
the tilted coordinates. -/
theorem exists_hasDerivAt_fingerCurve (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ}
    (hε : 0 < ε) (τ : ℝ) :
    ∃ ξ' η' : ℝ, HasDerivAt (fun t => (fingerCurve d x p h d₂ p' b x' t).1) ξ' τ ∧
      HasDerivAt (fingerHeight d h d₂ b) η' τ ∧ (0 < η' ∨ 0 < ξ' - ε * η') := by
  have hd : -d < d := by linarith [hF.d_pos]
  have hd₂ : -d₂ < d₂ := by linarith [hF.d₂_pos]
  have hp1 : 0 < p - x := by linarith [hF.x_lt]
  rcases lt_or_ge τ (2 * h - b - d₂) with h1 | h1
  · -- the turn
    have hev : fingerCurve d x p h d₂ p' b x' =ᶠ[𝓝 τ] turnCurve d x p h := by
      filter_upwards [Iio_mem_nhds h1] with t ht using fingerCurve_of_le hF x' ht.le
    have hT := (hasDerivAt_turnCurve d x p h τ).congr_of_eventuallyEq hev
    have hS := deriv_smoothStep_nonneg hd (τ - h)
    have hT1 : HasDerivAt (fun t => (fingerCurve d x p h d₂ p' b x' t).1)
        ((p - x) * deriv (smoothStep (-d) d) (τ - h)) τ :=
      hasDerivAt_fst_of_hasDerivAt hT
    have hT2 : HasDerivAt (fingerHeight d h d₂ b) (-(2 * smoothStep (-d) d (τ - h) - 1 +
        (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h)))) τ :=
      hasDerivAt_snd_of_hasDerivAt hT
    refine ⟨_, _, hT1, hT2, ?_⟩
    rcases lt_trichotomy (τ - h) 0 with hθ | hθ | hθ
    · left
      have := smoothStep_lt_half_of_neg hF.d_pos hθ
      nlinarith
    · right
      rw [hθ]
      have h0 : (0 : ℝ) = (-d + d) / 2 := by ring
      have h5 := deriv_smoothStep_midpoint_pos hd
      have h6 := smoothStep_midpoint hd
      rw [← h0] at h5 h6
      rw [h6]
      nlinarith [mul_pos hp1 h5]
    · right
      have := half_lt_smoothStep_of_pos hF.d_pos hθ
      nlinarith [mul_nonneg hp1.le hS, mul_pos hε (show (0 : ℝ) < 2 * smoothStep (-d) d (τ - h) -
        1 + (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h)) by nlinarith)]
  · -- the hairpin and the rest
    have hτ : h + d < τ := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos]
    have hs : HasDerivAt (fun t : ℝ => smoothStep (-d₂) d₂ (t - (2 * h - b)))
        (deriv (smoothStep (-d₂) d₂) (τ - (2 * h - b))) τ := by
      have a1 : HasDerivAt (smoothStep (-d₂) d₂) (deriv (smoothStep (-d₂) d₂) (τ - (2 * h - b)))
          (τ - (2 * h - b)) :=
        ((contDiff_smoothStep (-d₂) d₂).differentiable (by simp) _).hasDerivAt
      have a2 : HasDerivAt (fun t : ℝ => t - (2 * h - b)) 1 τ :=
        (hasDerivAt_id τ).sub_const _
      have a3 := a1.comp τ a2
      rw [mul_one] at a3
      exact a3
    have hθ : HasDerivAt (fun t : ℝ => t - (2 * h - b)) 1 τ := (hasDerivAt_id τ).sub_const _
    have hη : HasDerivAt (fingerHeight d h d₂ b)
        (1 * (2 * smoothStep (-d₂) d₂ (τ - (2 * h - b)) - 1) +
          (τ - (2 * h - b)) * (2 * deriv (smoothStep (-d₂) d₂) (τ - (2 * h - b)))) τ := by
      have hev : fingerHeight d h d₂ b =ᶠ[𝓝 τ] fun t =>
          b + (t - (2 * h - b)) * (2 * smoothStep (-d₂) d₂ (t - (2 * h - b)) - 1) := by
        filter_upwards [Ioi_mem_nhds hτ] with t ht
          using fingerHeight_of_ge' (x := x) (p := p) hF (le_of_lt ht)
      exact ((hθ.mul ((hs.const_mul 2).sub_const 1)).const_add b).congr_of_eventuallyEq hev
    have hq : HasDerivAt (fun t : ℝ => hairpinShift d₂ (p' - p) (t - (2 * h - b)))
        (deriv (hairpinShift d₂ (p' - p)) (τ - (2 * h - b))) τ := by
      have a1 : HasDerivAt (hairpinShift d₂ (p' - p))
          (deriv (hairpinShift d₂ (p' - p)) (τ - (2 * h - b))) (τ - (2 * h - b)) :=
        ((contDiff_hairpinShift d₂ (p' - p)).differentiable (by simp) _).hasDerivAt
      have a3 := a1.comp τ hθ
      rw [mul_one] at a3
      exact a3
    have hS := deriv_smoothStep_nonneg hd₂ (τ - (2 * h - b))
    have hQ := deriv_hairpinShift_nonneg (Δ := p' - p) hF.d₂_pos hF.d₂_le (τ - (2 * h - b))
    rcases le_or_gt τ (2 * h - b) with h2 | h2
    · -- the first half of the hairpin: the shift has not begun
      have hlt : fingerHeight d h d₂ b τ < 1 / 3 := by
        linarith [fingerHeight_le hF h2, hF.h_lt]
      have hev3 : ∀ᶠ t in 𝓝 τ, fingerHeight d h d₂ b t < 1 / 3 :=
        (contDiff_fingerHeight d h d₂ b).continuous.continuousAt.eventually_lt
          continuousAt_const hlt
      have hev : (fun t => (fingerCurve d x p h d₂ p' b x' t).1) =ᶠ[𝓝 τ] fun t =>
          p + hairpinShift d₂ (p' - p) (t - (2 * h - b)) := by
        filter_upwards [Ioi_mem_nhds hτ, hev3] with t ht ht3
        rw [fingerCurve_fst_of_le x p p' x' ht3.le,
          smoothStep_of_ge hd (show d ≤ t - h by linarith [show h + d < t from ht])]
        ring
      have hξ := (hq.const_add p).congr_of_eventuallyEq hev
      refine ⟨_, _, hξ, hη, Or.inr ?_⟩
      rcases h2.lt_or_eq with h3 | h3
      · have := smoothStep_lt_half_of_neg hF.d₂_pos (show τ - (2 * h - b) < 0 by linarith)
        nlinarith [mul_pos hε (show (0 : ℝ) < -(1 * (2 * smoothStep (-d₂) d₂
          (τ - (2 * h - b)) - 1) + (τ - (2 * h - b)) * (2 * deriv (smoothStep (-d₂) d₂)
          (τ - (2 * h - b)))) by nlinarith)]
      · have e0 : τ - (2 * h - b) = 0 := by rw [h3]; ring
        have h6 := smoothStep_midpoint hd₂
        rw [show (-d₂ + d₂) / 2 = (0 : ℝ) by ring] at h6
        rw [e0, h6, deriv_hairpinShift_zero hF.d₂_pos]
        norm_num
    · -- the finger rises
      have hdiff : DifferentiableAt ℝ (fun t => (fingerCurve d x p h d₂ p' b x' t).1) τ :=
        ((contDiff_fingerCurve d x p h d₂ p' b x').fst.differentiable (by simp)) τ
      refine ⟨_, _, hdiff.hasDerivAt, hη, Or.inl ?_⟩
      have := half_lt_smoothStep_of_pos hF.d₂_pos (show 0 < τ - (2 * h - b) by linarith)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ τ - (2 * h - b) by linarith) hS]

/-! ### The finger run by its final height -/

/-- The finger, run so that its parameter is its height before the height `σ₁` and after the
height `σ₂`: the turn, the two columns of the band and the hairpin are passed between the
parameters `σ₁` and `σ₂`. -/
def fingerStart (d x p h d₂ p' b x' σ₁ σ₂ σ : ℝ) : ℝ × ℝ :=
  fingerCurve d x p h d₂ p' b x' (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ)

variable {σ₁ σ₂ σ : ℝ}

/-- The finger run by its final height, `fingerStart d x p h d₂ p' b x' σ₁ σ₂`, is a smooth plane
curve. -/
theorem contDiff_fingerStart (d x p h d₂ p' b x' σ₁ σ₂ : ℝ) :
    ContDiff ℝ ∞ (fingerStart d x p h d₂ p' b x' σ₁ σ₂) :=
  (contDiff_fingerCurve d x p h d₂ p' b x').comp
    (contDiff_id.add (contDiff_const.mul (contDiff_smoothStep σ₁ σ₂)))

/-- Before the height `σ₁` the finger runs up the column `x`. -/
theorem fingerStart_of_le (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) (h1 : σ₁ < σ₂)
    (h2 : σ₂ ≤ h - d) (hσ : σ ≤ σ₁) : fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ = (x, σ) := by
  rw [fingerStart, smoothStep_of_le h1 hσ, mul_zero, add_zero,
    fingerCurve_of_le hF x' (by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos]),
    turnCurve_of_le hF.d_pos (by linarith)]

/-- After the height `σ₂` the finger is the shift from the column `p'` to the column `x'`, run
by its height. -/
theorem fingerStart_of_ge (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂)
    (hσ : σ₂ ≤ σ) : fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ =
      (p' + (x' - p') * smoothStep (1 / 3) (2 / 3) σ, σ) := by
  rw [fingerStart, smoothStep_of_ge h1 hσ, mul_one,
    fingerCurve_of_ge hF x' (by linarith [hF.hairpin_neg])]
  simp only [shiftCurve, Prod.mk.injEq]
  constructor
  · have e : 1 - (1 + 2 * (h - b) - (σ + 2 * (h - b))) = σ := by ring
    rw [e]
    ring
  · ring

/-- The time of the finger at the parameter `σ` is at least `σ` and at most `σ + 2 * (h - b)`. -/
theorem fingerTime_mem (hF : IsFinger d x p h d₂ p' b) (σ₁ σ₂ σ : ℝ) :
    σ ≤ σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ ∧
      σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ ≤ σ + 2 * (h - b) := by
  have h0 := smoothStep_nonneg σ₁ σ₂ σ
  have h1 := smoothStep_le_one σ₁ σ₂ σ
  have hb : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  constructor <;> nlinarith

/-- The time of the finger increases with the parameter. -/
theorem fingerTime_lt (hF : IsFinger d x p h d₂ p' b) (h1 : σ₁ < σ₂) {σ σ' : ℝ}
    (hlt : σ < σ') :
    σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ < σ' + 2 * (h - b) * smoothStep σ₁ σ₂ σ' := by
  have hm := monotone_smoothStep h1 hlt.le
  have hb : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  nlinarith

/-- In tilted coordinates the finger, run by its final height, never goes weakly to the left
and down. -/
theorem fingerStart_tilt (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h1 : σ₁ < σ₂) {σ σ' : ℝ} (hlt : σ < σ') :
    (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).1 - ε * (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 <
        (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ').1 -
          ε * (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ').2 ∨
      (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 < (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ').2 :=
  fingerCurve_tilt hF x' hε (fingerTime_lt hF h1 hlt)

/-- The velocity of the finger, run by its final height: at every parameter the finger rises,
or it moves to the right in the tilted coordinates. -/
theorem exists_hasDerivAt_fingerStart (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ}
    (hε : 0 < ε) (h1 : σ₁ < σ₂) (σ : ℝ) :
    ∃ ξ' η' : ℝ, HasDerivAt (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).1) ξ' σ ∧
      HasDerivAt (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).2) η' σ ∧
      (0 < η' ∨ 0 < ξ' - ε * η') := by
  obtain ⟨ξ', η', hξ, hη, hc⟩ := exists_hasDerivAt_fingerCurve hF x' hε
    (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ)
  have hφ : HasDerivAt (fun t : ℝ => t + 2 * (h - b) * smoothStep σ₁ σ₂ t)
      (1 + 2 * (h - b) * deriv (smoothStep σ₁ σ₂) σ) σ :=
    (hasDerivAt_id σ).add
      ((((contDiff_smoothStep σ₁ σ₂).differentiable (by simp)) σ).hasDerivAt.const_mul _)
  have hb : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  have hpos : 0 < 1 + 2 * (h - b) * deriv (smoothStep σ₁ σ₂) σ := by
    have := deriv_smoothStep_nonneg h1 σ
    nlinarith
  have hξ2 := hξ.comp σ hφ
  have hη2 := hη.comp σ hφ
  refine ⟨ξ' * (1 + 2 * (h - b) * deriv (smoothStep σ₁ σ₂) σ),
    η' * (1 + 2 * (h - b) * deriv (smoothStep σ₁ σ₂) σ), hξ2, hη2, ?_⟩
  rcases hc with hc | hc
  · exact Or.inl (mul_pos hc hpos)
  · right
    have := mul_pos hc hpos
    nlinarith

/-! ### The retraction of the finger -/

/-- **The retraction of the finger**: a family of plane curves with the parameters `(u, σ)`.
For `u ≤ 0` it is the finger, run by its final height. Up to `u = 1 / 2` every point moves
along a line of direction `(ε, 1)` to its final height `σ`, so that the curve becomes a graph
over the second coordinate; then the first coordinate moves to that of the curve that runs up
the column `x`, shifts to the column `x'` between the heights `1 / 3` and `2 / 3` and runs up
the column `x'`, which is reached for `u ≥ 1`. -/
def fingerFamily (ε d x p h d₂ p' b x' σ₁ σ₂ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2).1 +
      ε * smoothStep 0 (1 / 2) z.1 * (z.2 - (fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2).2) +
      smoothStep (1 / 2) 1 z.1 * (x + (x' - x) * smoothStep (1 / 3) (2 / 3) z.2 -
        ((fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2).1 +
          ε * (z.2 - (fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2).2))),
    (1 - smoothStep 0 (1 / 2) z.1) * (fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2).2 +
      smoothStep 0 (1 / 2) z.1 * z.2)

/-- The retraction of the finger `fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂` is a smooth map of the
plane of the parameters `(u, σ)`. -/
theorem contDiff_fingerFamily (ε d x p h d₂ p' b x' σ₁ σ₂ : ℝ) :
    ContDiff ℝ ∞ (fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂) := by
  have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => fingerStart d x p h d₂ p' b x' σ₁ σ₂ z.2 :=
    (contDiff_fingerStart d x p h d₂ p' b x' σ₁ σ₂).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothStep 0 (1 / 2) z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothStep (1 / 2) 1 z.1 :=
    (contDiff_smoothStep _ _).comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothStep (1 / 3) (2 / 3) z.2 :=
    (contDiff_smoothStep _ _).comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 := contDiff_snd
  unfold fingerFamily
  exact ((hc.fst.add ((contDiff_const.mul h1).mul (hs.sub hc.snd))).add
    (h2.mul ((contDiff_const.add (contDiff_const.mul h3)).sub
      (hc.fst.add (contDiff_const.mul (hs.sub hc.snd)))))).prodMk
    (((contDiff_const.sub h1).mul hc.snd).add (h1.mul hs))

/-- The retraction starts at the finger. -/
theorem fingerFamily_zero (ε d x p h d₂ p' b x' σ₁ σ₂ σ : ℝ) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (0, σ) = fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ := by
  have h1 : smoothStep 0 (1 / 2) 0 = 0 := smoothStep_of_le (by norm_num) le_rfl
  have h2 : smoothStep (1 / 2) 1 0 = 0 := smoothStep_of_le (by norm_num) (by norm_num)
  refine Prod.ext ?_ ?_
  · simp only [fingerFamily, h1, h2]
    ring
  · simp only [fingerFamily, h1]
    ring

/-- The retraction ends at the curve that runs up the column `x`, shifts to the column `x'`
and runs up the column `x'`, run by its height. -/
theorem fingerFamily_one (ε d x p h d₂ p' b x' σ₁ σ₂ σ : ℝ) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (1, σ) =
      (x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ, σ) := by
  have h1 : smoothStep 0 (1 / 2) 1 = 1 := smoothStep_of_ge (by norm_num) (by norm_num)
  have h2 : smoothStep (1 / 2) 1 1 = 1 := smoothStep_of_ge (by norm_num) le_rfl
  refine Prod.ext ?_ ?_
  · simp only [fingerFamily, h1, h2]
    ring
  · simp only [fingerFamily, h1]
    ring

/-- The retraction does not move the points below the height `σ₁`. -/
theorem fingerFamily_of_le (hF : IsFinger d x p h d₂ p' b) (ε x' u : ℝ) (h1 : σ₁ < σ₂)
    (h2 : σ₂ ≤ h - d) (hσ : σ ≤ σ₁) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) = (x, σ) := by
  have h3 : smoothStep (1 / 3) (2 / 3) σ = 0 :=
    smoothStep_of_le (by norm_num) (by linarith [hF.h_lt, hF.d_pos])
  simp only [fingerFamily, fingerStart_of_le hF x' h1 h2 hσ, h3, Prod.mk.injEq]
  constructor <;> ring

/-- The retraction does not move the points above the height `2 / 3`. -/
theorem fingerFamily_of_ge (hF : IsFinger d x p h d₂ p' b) (ε x' u : ℝ) (h0 : 0 ≤ σ₁)
    (h1 : σ₁ < σ₂) (h2 : σ₂ ≤ h - d) (hσ : 2 / 3 ≤ σ) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) = (x', σ) := by
  have h3 : smoothStep (1 / 3) (2 / 3) σ = 1 := smoothStep_of_ge (by norm_num) hσ
  simp only [fingerFamily,
    fingerStart_of_ge hF x' h0 h1 (show σ₂ ≤ σ by linarith [hF.h_lt, hF.d_pos]), h3,
    Prod.mk.injEq]
  constructor <;> ring

/-- In the first half of the retraction the curves are those of the tilt homotopy. -/
theorem fingerFamily_of_le_half (ε d x p h d₂ p' b x' σ₁ σ₂ : ℝ) {u : ℝ} (hu : u ≤ 1 / 2)
    (σ : ℝ) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) =
      tiltCurve ε (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).1)
        (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).2) id (smoothStep 0 (1 / 2) u) σ := by
  have h2 : smoothStep (1 / 2) 1 u = 0 := smoothStep_of_le (by norm_num) hu
  refine Prod.ext ?_ ?_
  · simp only [fingerFamily, tiltCurve, h2, id]
    ring
  · simp only [fingerFamily, tiltCurve, id]

/-- In the second half of the retraction the curves are graphs over the second coordinate. -/
theorem fingerFamily_snd_of_half_le (ε d x p h d₂ p' b x' σ₁ σ₂ : ℝ) {u : ℝ} (hu : 1 / 2 ≤ u)
    (σ : ℝ) : (fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ)).2 = σ := by
  have h1 : smoothStep 0 (1 / 2) u = 1 := smoothStep_of_ge (by norm_num) hu
  simp only [fingerFamily, h1]
  ring

/-- **The curves of the retraction are injective.** -/
theorem fingerFamily_injective (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ} (hε : 0 < ε)
    (h1 : σ₁ < σ₂) {u : ℝ} :
    Function.Injective fun σ => fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) := by
  rcases le_total u (1 / 2) with hu | hu
  · have hθ : smoothStep 0 (1 / 2) u ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    have hinj := injOn_tiltCurve (ε := ε)
      (ξ := fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).1)
      (η := fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).2) (Y := id) (I := univ)
      (fun σ _ σ' _ hlt => fingerStart_tilt hF x' hε h1 hlt)
      (fun a _ b _ hab => hab) hθ
    intro σ σ' he
    simp only [fingerFamily_of_le_half ε d x p h d₂ p' b x' σ₁ σ₂ hu] at he
    exact hinj (mem_univ σ) (mem_univ σ') he
  · intro σ σ' he
    have := congrArg Prod.snd he
    simp only [fingerFamily_snd_of_half_le ε d x p h d₂ p' b x' σ₁ σ₂ hu] at this
    exact this

/-- **The curves of the retraction have nowhere vanishing velocity.** -/
theorem deriv_fingerFamily_ne_zero (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε : ℝ}
    (hε : 0 < ε) (h1 : σ₁ < σ₂) (u σ : ℝ) :
    deriv (fun σ => fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ)) σ ≠ 0 := by
  rcases le_total u (1 / 2) with hu | hu
  · have hθ : smoothStep 0 (1 / 2) u ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    have e : (fun σ => fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ)) =
        tiltCurve ε (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).1)
          (fun t => (fingerStart d x p h d₂ p' b x' σ₁ σ₂ t).2) id (smoothStep 0 (1 / 2) u) :=
      funext fun σ => fingerFamily_of_le_half ε d x p h d₂ p' b x' σ₁ σ₂ hu σ
    rw [e]
    obtain ⟨ξ', η', hξ, hη, hc⟩ := exists_hasDerivAt_fingerStart hF x' hε h1 σ
    exact deriv_tiltCurve_ne_zero hξ hη (hasDerivAt_id σ) hc one_pos hθ
  · have hsm : ContDiff ℝ ∞ fun σ : ℝ => fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) :=
      (contDiff_fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂).comp
        (contDiff_const.prodMk contDiff_id)
    have hd := hasDerivAt_snd_of_hasDerivAt ((hsm.differentiable (by simp)) σ).hasDerivAt
    have e : (fun s => (fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, s)).2) = fun s => s :=
      funext fun s => fingerFamily_snd_of_half_le ε d x p h d₂ p' b x' σ₁ σ₂ hu s
    rw [e] at hd
    have h2 := hd.unique (hasDerivAt_id σ)
    intro h0
    rw [h0] at h2
    exact zero_ne_one h2

/-! ### The region swept by the retraction -/

/-- For non-negative parameters the finger stays above the bottom of the hairpin. -/
theorem le_fingerStart_snd (hF : IsFinger d x p h d₂ p' b) (x' σ₁ σ₂ : ℝ) (hσ : 0 ≤ σ) :
    b ≤ (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 := by
  have ht := (fingerTime_mem hF σ₁ σ₂ σ).1
  show b ≤ fingerHeight d h d₂ b (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ)
  rcases le_or_gt (h + d) (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) with h1 | h1
  · exact le_fingerHeight (x := x) (p := p) hF h1
  · rw [fingerHeight_of_le (x := x) (p := p) hF (by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos])]
    have h2 := le_turnCurve_snd (x := x) (p := p) (h := h)
      (τ := σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) hF.d_pos
    have h3 : |σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - h| ≤ h := by
      rw [abs_le]
      constructor <;> linarith [hF.d_lt]
    linarith [hF.hairpin_neg, hF.d₂_pos]

/-- The finger, run by its final height, is not higher than the top of the turn and its
parameter. -/
theorem fingerStart_snd_le (hF : IsFinger d x p h d₂ p' b) (x' σ₁ σ₂ σ : ℝ) :
    (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 ≤ max h σ := by
  have ht := (fingerTime_mem hF σ₁ σ₂ σ).2
  show fingerHeight d h d₂ b (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) ≤ max h σ
  rcases le_or_gt (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) (2 * h - b) with h1 | h1
  · exact (fingerHeight_le hF h1).trans (le_max_left _ _)
  · exact ((fingerHeight_le_sub hF h1.le).trans (by linarith)).trans (le_max_right _ _)

/-- Below the height `1 / 3` the finger lies between the columns `x` and `p'`. -/
theorem fingerStart_fst_mem (hF : IsFinger d x p h d₂ p' b) (x' σ₁ σ₂ : ℝ)
    (hη : (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 ≤ 1 / 3) :
    x ≤ (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).1 ∧
      (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).1 ≤ p' := by
  rw [fingerStart] at hη ⊢
  rw [fingerCurve_fst_of_le x p p' x' hη]
  have a0 := smoothStep_nonneg (-d) d (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - h)
  have a1 := smoothStep_le_one (-d) d (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - h)
  obtain ⟨b0, b1⟩ := hairpinShift_mem (Δ := p' - p) hF.d₂_pos hF.d₂_le
    (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - (2 * h - b))
  have hp1 : 0 < p - x := by linarith [hF.x_lt]
  constructor <;> nlinarith

/-- A point of the finger below the height `σ₁`, at a parameter after `σ₁`, lies on the right of
the column `p`. -/
theorem le_fingerStart_fst (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) (h1 : σ₁ < σ₂)
    (h2 : σ₂ ≤ h - d) (hσ : σ₁ ≤ σ) (hlow : (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 < σ₁) :
    p ≤ (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).1 := by
  have ht := (fingerTime_mem hF σ₁ σ₂ σ).1
  have hη : (fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ).2 ≤ 1 / 3 := by
    linarith [hF.h_lt, hF.d_pos]
  rw [fingerStart] at hlow hη ⊢
  have hge : h + d ≤ σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ := by
    by_contra hc
    push Not at hc
    rw [fingerCurve_snd, fingerHeight_of_le (x := x) (p := p) hF
      (by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos])] at hlow
    rcases le_or_gt (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) (h - d) with h3 | h3
    · rw [turnCurve_of_le hF.d_pos h3] at hlow
      simp only at hlow
      linarith
    · have h4 := le_turnCurve_snd (x := x) (p := p) (h := h)
        (τ := σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ) hF.d_pos
      have h5 : |σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - h| < d := by
        rw [abs_lt]
        constructor <;> linarith
      linarith
  rw [fingerCurve_fst_of_le x p p' x' hη,
    smoothStep_of_ge (by linarith [hF.d_pos]) (show d ≤ σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - h
      by linarith)]
  obtain ⟨b0, -⟩ := hairpinShift_mem (Δ := p' - p) hF.d₂_pos hF.d₂_le
    (σ + 2 * (h - b) * smoothStep σ₁ σ₂ σ - (2 * h - b))
  linarith

/-- **The region swept by the retraction.** For a parameter between `σ₁` and `2 / 3`, every
point of the retraction lies in one of two rectangles: above the height `σ₁`, between the
columns `min x x' - w` and `max (p' + w) x'`; or above the bottom `b` of the hairpin, between
the columns `p` and `p' + w`. Here `w` bounds the horizontal displacement `ε * (h - b)`. -/
theorem fingerFamily_mem (hF : IsFinger d x p h d₂ p' b) (x' : ℝ) {ε w : ℝ} (hε : 0 ≤ ε)
    (hw : ε * (h - b) ≤ w) (h0 : 0 ≤ σ₁) (h1 : σ₁ < σ₂) (h2 : σ₂ ≤ h - d) {u : ℝ}
    (hσ : σ ∈ Icc σ₁ (2 / 3)) :
    fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) ∈
      Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc σ₁ (2 / 3) ∪
        Icc p (p' + w) ×ˢ Icc b (2 / 3) := by
  have hb : 0 < h - b := by linarith [hF.hairpin_neg, hF.d_lt, hF.d_pos, hF.d₂_pos]
  have hw0 : 0 ≤ w := (mul_nonneg hε hb.le).trans hw
  obtain ⟨c, hc⟩ : ∃ c, c = fingerStart d x p h d₂ p' b x' σ₁ σ₂ σ := ⟨_, rfl⟩
  have hcb : b ≤ c.2 := hc ▸ le_fingerStart_snd hF x' σ₁ σ₂ (h0.trans hσ.1)
  have hcm : c.2 ≤ max h σ := hc ▸ fingerStart_snd_le hF x' σ₁ σ₂ σ
  -- the shift curve and the final curve lie between the columns
  have s0 := smoothStep_nonneg (1 / 3) (2 / 3) σ
  have s1 := smoothStep_le_one (1 / 3) (2 / 3) σ
  have hlo : min x x' - w ≤ x := by linarith [min_le_left x x']
  have hlo' : min x x' - w ≤ x' := by linarith [min_le_right x x']
  have hhi : p' + w ≤ max (p' + w) x' := le_max_left _ _
  have hhi' : x' ≤ max (p' + w) x' := le_max_right _ _
  have hxp : x < p' := hF.x_lt.trans hF.p_lt
  have hg : min x x' - w ≤ x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ ∧
      x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ ≤ max (p' + w) x' := by
    rcases le_total x x' with hxx | hxx
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  -- the displacement of the point along its line
  have hdisp : |σ - c.2| ≤ h - b ∧ (σ₂ ≤ σ → c.2 = σ) := by
    refine ⟨?_, fun h3 => ?_⟩
    · rcases le_or_gt σ₂ σ with h3 | h3
      · rw [hc, fingerStart_of_ge hF x' h0 h1 h3]
        simp only [sub_self, abs_zero]
        exact hb.le
      · rw [abs_le]
        have : max h σ = h := max_eq_left (by linarith [hF.d_pos])
        rw [this] at hcm
        constructor <;> linarith [hF.d_pos, hσ.1, hF.hairpin_neg, hF.d₂_pos]
    · rw [hc, fingerStart_of_ge hF x' h0 h1 h3]
  have hm : ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → |ε * θ * (σ - c.2)| ≤ w := by
    intro θ hθ
    rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg hθ.1]
    have e1 : ε * θ * |σ - c.2| ≤ ε * 1 * (h - b) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hθ.2 hε) hdisp.1 (abs_nonneg _) (by positivity)
    linarith
  -- the first coordinate of the point of the finger
  have hc1 : min x x' - w ≤ c.1 - w ∧ c.1 + w ≤ max (p' + w) x' ∨
      (σ₂ ≤ σ ∧ min x x' - w ≤ c.1 ∧ c.1 ≤ max (p' + w) x') := by
    rcases le_or_gt σ₂ σ with h3 | h3
    · right
      refine ⟨h3, ?_⟩
      rw [hc, fingerStart_of_ge hF x' h0 h1 h3]
      simp only
      rcases le_total p' x' with hxx | hxx
      · constructor <;> nlinarith [min_le_left x x']
      · constructor <;> nlinarith [min_le_right x x']
    · left
      have hη : c.2 ≤ 1 / 3 := by
        have : max h σ = h := max_eq_left (by linarith [hF.d_pos])
        rw [this] at hcm
        linarith [hF.h_lt]
      have := fingerStart_fst_mem hF x' σ₁ σ₂ (σ := σ) (hc ▸ hη)
      rw [← hc] at this
      constructor <;> linarith [min_le_left x x']
  have hσ2 : σ ≤ 2 / 3 := hσ.2
  rcases le_total u (1 / 2) with hu | hu
  · -- the tilt
    have hθ : smoothStep 0 (1 / 2) u ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    obtain ⟨θ, hθdef⟩ : ∃ θ, θ = smoothStep 0 (1 / 2) u := ⟨_, rfl⟩
    rw [← hθdef] at hθ
    have hP : fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) =
        (c.1 + ε * θ * (σ - c.2), (1 - θ) * c.2 + θ * σ) := by
      have hθ2 : smoothStep (1 / 2) 1 u = 0 := smoothStep_of_le (by norm_num) hu
      refine Prod.ext ?_ ?_
      · simp only [fingerFamily, hθ2, ← hc, ← hθdef]
        ring
      · simp only [fingerFamily, ← hc, ← hθdef]
    rw [hP]
    have hm' := abs_le.1 (hm θ hθ)
    rcases le_or_gt σ₁ c.2 with h3 | h3
    · left
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rcases hc1 with h4 | h4
        · linarith
        · rw [hdisp.2 h4.1, sub_self, mul_zero, add_zero]
          exact h4.2.1
      · rcases hc1 with h4 | h4
        · linarith
        · rw [hdisp.2 h4.1, sub_self, mul_zero, add_zero]
          exact h4.2.2
      · show σ₁ ≤ (1 - θ) * c.2 + θ * σ
        nlinarith [hθ.1, hθ.2, hσ.1]
      · show (1 - θ) * c.2 + θ * σ ≤ 2 / 3
        have : c.2 ≤ 2 / 3 := hcm.trans (max_le (by linarith [hF.h_lt]) hσ2)
        nlinarith [hθ.1, hθ.2]
    · right
      have h4 : σ < σ₂ := by
        by_contra h5
        push Not at h5
        linarith [hdisp.2 h5, hσ.1]
      have hη : c.2 ≤ 1 / 3 := by linarith [hF.h_lt, hF.d_pos]
      have hf := fingerStart_fst_mem hF x' σ₁ σ₂ (σ := σ) (hc ▸ hη)
      have hp := le_fingerStart_fst hF x' h1 h2 hσ.1 (hc ▸ h3)
      rw [← hc] at hf hp
      have hpos : 0 ≤ ε * θ * (σ - c.2) :=
        mul_nonneg (mul_nonneg hε hθ.1) (by linarith [hσ.1])
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · show p ≤ c.1 + ε * θ * (σ - c.2)
        linarith
      · show c.1 + ε * θ * (σ - c.2) ≤ p' + w
        linarith [hf.2]
      · show b ≤ (1 - θ) * c.2 + θ * σ
        nlinarith [hθ.1, hθ.2, hσ.1]
      · show (1 - θ) * c.2 + θ * σ ≤ 2 / 3
        nlinarith [hθ.1, hθ.2, hσ.1]
  · -- the graphs over the second coordinate
    left
    have hθ1 : smoothStep 0 (1 / 2) u = 1 := smoothStep_of_ge (by norm_num) hu
    obtain ⟨θ, hθdef⟩ : ∃ θ, θ = smoothStep (1 / 2) 1 u := ⟨_, rfl⟩
    have hθ : θ ∈ Icc (0 : ℝ) 1 :=
      hθdef ▸ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    have hP : fingerFamily ε d x p h d₂ p' b x' σ₁ σ₂ (u, σ) =
        ((1 - θ) * (c.1 + ε * (σ - c.2)) + θ * (x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ),
          σ) := by
      refine Prod.ext ?_ ?_
      · simp only [fingerFamily, hθ1, ← hc, ← hθdef]
        ring
      · simp only [fingerFamily, hθ1]
        ring
    rw [hP]
    have hm' := abs_le.1 (hm 1 ⟨zero_le_one, le_rfl⟩)
    rw [mul_one] at hm'
    have ha : min x x' - w ≤ c.1 + ε * (σ - c.2) ∧ c.1 + ε * (σ - c.2) ≤ max (p' + w) x' := by
      rcases hc1 with h4 | h4
      · constructor <;> linarith
      · rw [hdisp.2 h4.1, sub_self, mul_zero, add_zero]
        exact h4.2
    refine ⟨⟨?_, ?_⟩, hσ⟩
    · show min x x' - w ≤ (1 - θ) * (c.1 + ε * (σ - c.2)) +
        θ * (x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ)
      have e1 := mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.2 hθ.2)
      have e2 := mul_le_mul_of_nonneg_left hg.1 hθ.1
      linarith
    · show (1 - θ) * (c.1 + ε * (σ - c.2)) +
        θ * (x + (x' - x) * smoothStep (1 / 3) (2 / 3) σ) ≤ max (p' + w) x'
      have e1 := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hθ.2)
      have e2 := mul_le_mul_of_nonneg_left hg.2 hθ.1
      linarith

end RibbonGraphB

end
