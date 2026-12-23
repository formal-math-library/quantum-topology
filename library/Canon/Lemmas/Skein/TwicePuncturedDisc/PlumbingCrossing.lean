/-
Smooth passages of the band of the plumbing from one leaf to another, and curves of the plane
continued by a translation.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingSmooth
import Canon.Lemmas.Skein.Punctured.CrossSqueeze
import Canon.Lemmas.Skein.Punctured.Cell

/-!
# Crossings of the band of the plumbing

The immersion `Skein.TwicePuncturedDisc.Plumbing.planeMap` of the plumbing of two bands is given
on the band by an angle and a transverse coordinate.  The leaves of constant angle of the band
are the vertical lines of the plane above and below the thin zone about the core where the band
is sheared, and they are curved inside this zone.  A lift of a simple closed curve of the
punctured torus which is to have an explicit image must therefore pass the band along a leaf,
turn into the core, follow the core, and leave it along another leaf.  This file constructs such
a passage as a smooth curve, the crossing, and the tools to assemble crossings into lifts of
simple closed curves.

* The height over the core is the `rise`, a smooth odd monotone function which vanishes on a
  neighbourhood of `0` and is the identity away from it.
* The `crossing` with the angle function `Θ` has the angle `Θ x` in the band and the rise as its
  height: the map of the plane sends it to the fold of an explicit curve of the cylinder.  When
  `Θ` is constant outside `[-1/80, 1/80]`, the crossing is a vertical line below and above the
  band.
* The `sweep` is an angle function which goes monotonically from one angle to another.
* On the vertical lines in the strip, at height not too close to the core of the band, the map
  of the plane is the fold of the arch of the strip.
* A smooth curve of the plane which obeys `c (x + 1) = c x + w` on an interval of parameters is
  continued to all parameters by this rule (`periodize`); when its velocity vanishes nowhere, it
  avoids the lattice and has no two points differing by a lattice vector in one period, the
  continuation is the lift of a simple closed curve of the punctured torus.

## Main definitions and results

* `Skein.TwicePuncturedDisc.Plumbing.rise`, `Skein.TwicePuncturedDisc.Plumbing.sweep`,
  `Skein.TwicePuncturedDisc.Plumbing.crossing`: the rise, the sweep and the crossing.
* `Skein.TwicePuncturedDisc.Plumbing.planeMap_crossing`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_crossing`: the image of the crossing and the
  height over it.
* `Skein.TwicePuncturedDisc.Plumbing.planeMap_vertical`,
  `Skein.TwicePuncturedDisc.Plumbing.planeHeight_vertical`: the same on the vertical lines in
  the strip.
* `Skein.TwicePuncturedDisc.Plumbing.crossing_mem_cross`,
  `Skein.TwicePuncturedDisc.Plumbing.eq_of_crossing_sub_mem_lattice`: the crossing lies in the
  thin cross and is injective modulo the lattice.
* `Skein.TwicePuncturedDisc.Plumbing.periodize`,
  `Skein.TwicePuncturedDisc.Plumbing.isPLoop_periodize`: the continuation of a curve by a
  translation is the lift of a simple closed curve.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-! ### The rise -/

/-- The rise: a smooth odd function which vanishes for `|80 x| ≤ √(24/25)`, is the identity for
`|80 x| ≥ 7/5`, and increases in between. -/
def rise (x : ℝ) : ℝ :=
  x * smoothTransition ((80 * x) ^ 2 - 24 / 25)

/-- The rise vanishes on the flat `(80 x)² ≤ 24/25`. -/
theorem rise_of_sq_le {x : ℝ} (h : (80 * x) ^ 2 ≤ 24 / 25) : rise x = 0 := by
  rw [rise, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The rise is the identity where `(80 x)² ≥ 49/25`. -/
theorem rise_of_le_sq {x : ℝ} (h : 49 / 25 ≤ (80 * x) ^ 2) : rise x = x := by
  rw [rise, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The rise is the identity on `x ≤ -7/400`. -/
theorem rise_of_le {x : ℝ} (h : x ≤ -(7 / 400)) : rise x = x :=
  rise_of_le_sq (by nlinarith)

/-- The rise is the identity on `x ≥ 7/400`. -/
theorem rise_of_ge {x : ℝ} (h : 7 / 400 ≤ x) : rise x = x :=
  rise_of_le_sq (by nlinarith)

/-- The rise is odd. -/
theorem rise_neg (x : ℝ) : rise (-x) = -rise x := by
  rw [rise, rise, show (80 * -x) ^ 2 = (80 * x) ^ 2 by ring]
  ring

/-- The rise is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (80 * x) ^ 2 - 24 / 25 :=
    ((contDiff_const.mul contDiff_id).pow 2).sub contDiff_const
  exact contDiff_id.mul (smoothTransition.contDiff.comp h)

/-- The rise is at most the identity in absolute value. -/
theorem abs_rise_le (x : ℝ) : |rise x| ≤ |x| := by
  rw [rise, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg x) (smoothTransition.le_one _)

/-- The rise is nonnegative on the nonnegative numbers. -/
theorem rise_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ rise x :=
  mul_nonneg h (smoothTransition.nonneg _)

/-- The rise is nonpositive on the nonpositive numbers. -/
theorem rise_nonpos {x : ℝ} (h : x ≤ 0) : rise x ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg h (smoothTransition.nonneg _)

/-- The rise vanishes exactly on the flat. -/
theorem rise_eq_zero_iff {x : ℝ} : rise x = 0 ↔ (80 * x) ^ 2 ≤ 24 / 25 := by
  refine ⟨fun h => ?_, rise_of_sq_le⟩
  by_contra hx
  rw [not_le] at hx
  have hS := smoothTransition.pos_of_pos (x := (80 * x) ^ 2 - 24 / 25) (by linarith)
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  exact mul_ne_zero hx0 hS.ne' h

/-- The rise is monotone. -/
theorem monotone_rise : Monotone rise := by
  have key : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → rise x ≤ rise y := by
    intro x y hx hxy
    have h1 : smoothTransition ((80 * x) ^ 2 - 24 / 25) ≤
        smoothTransition ((80 * y) ^ 2 - 24 / 25) :=
      smoothTransition.monotone (by nlinarith)
    exact mul_le_mul hxy h1 (smoothTransition.nonneg _) (hx.trans hxy)
  intro x y hxy
  rcases le_total 0 x with hx | hx
  · exact key hx hxy
  · rcases le_total 0 y with hy | hy
    · exact (rise_nonpos hx).trans (rise_nonneg hy)
    · have := key (neg_nonneg.2 hy) (neg_le_neg hxy)
      rw [rise_neg, rise_neg] at this
      linarith

/-- Two numbers with the same nonzero rise are equal. -/
theorem eq_of_rise_eq {x y : ℝ} (h : rise x = rise y) (h0 : rise x ≠ 0) : x = y := by
  have key : ∀ {x y : ℝ}, 0 < rise x → rise x = rise y → ¬x < y := by
    intro x y hpos h hxy
    have hx : 0 < x := by
      by_contra hx
      exact absurd (rise_nonpos (not_lt.1 hx)) (not_le.2 hpos)
    have h1 : smoothTransition ((80 * x) ^ 2 - 24 / 25) ≤
        smoothTransition ((80 * y) ^ 2 - 24 / 25) :=
      smoothTransition.monotone (by nlinarith)
    have h2 : 0 < smoothTransition ((80 * y) ^ 2 - 24 / 25) := by
      have hy : 0 < rise y := h ▸ hpos
      by_contra h2
      have h3 : smoothTransition ((80 * y) ^ 2 - 24 / 25) = 0 :=
        le_antisymm (not_lt.1 h2) (smoothTransition.nonneg _)
      rw [rise, h3, mul_zero] at hy
      exact lt_irrefl _ hy
    have h3 : rise x < rise y := by
      rw [rise, rise]
      calc x * smoothTransition ((80 * x) ^ 2 - 24 / 25)
          ≤ x * smoothTransition ((80 * y) ^ 2 - 24 / 25) := mul_le_mul_of_nonneg_left h1 hx.le
        _ < y * smoothTransition ((80 * y) ^ 2 - 24 / 25) := mul_lt_mul_of_pos_right hxy h2
    exact h3.ne h
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hx' : 0 < rise (-x) := by rw [rise_neg]; linarith
    have h' : rise (-x) = rise (-y) := by rw [rise_neg, rise_neg, h]
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd (neg_lt_neg hxy) (key (h' ▸ hx') h'.symm)
    · exact hxy
    · exact absurd (neg_lt_neg hxy) (key hx' h')
  · rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd hxy (key hpos h)
    · exact hxy
    · exact absurd hxy (key (h ▸ hpos) h.symm)

/-- The derivative of the rise. -/
theorem hasDerivAt_rise (x : ℝ) :
    HasDerivAt rise (smoothTransition ((80 * x) ^ 2 - 24 / 25) +
      12800 * x ^ 2 * deriv smoothTransition ((80 * x) ^ 2 - 24 / 25)) x := by
  have hS : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have d1 : HasDerivAt (fun y : ℝ => (80 * y) ^ 2 - 24 / 25) (12800 * x) x := by
    have := (((hasDerivAt_id x).const_mul 80).pow 2).sub_const (24 / 25 : ℝ)
    refine this.congr_deriv ?_
    simp
    ring
  have e1 := (hS ((80 * x) ^ 2 - 24 / 25)).hasDerivAt.comp x d1
  have key := (hasDerivAt_id x).mul e1
  refine key.congr_deriv ?_
  simp
  ring

/-- The derivative of the rise is nonnegative. -/
theorem deriv_rise_nonneg (x : ℝ) : 0 ≤ deriv rise x :=
  monotone_rise.deriv_nonneg

/-- The derivative of the rise is positive off the flat. -/
theorem deriv_rise_pos {x : ℝ} (h : 24 / 25 < (80 * x) ^ 2) : 0 < deriv rise x := by
  rw [(hasDerivAt_rise x).deriv]
  have h1 := smoothTransition.pos_of_pos (x := (80 * x) ^ 2 - 24 / 25) (by linarith)
  have h2 : 0 ≤ deriv smoothTransition ((80 * x) ^ 2 - 24 / 25) :=
    smoothTransition.monotone.deriv_nonneg
  have h3 : 0 ≤ 12800 * x ^ 2 * deriv smoothTransition ((80 * x) ^ 2 - 24 / 25) :=
    mul_nonneg (by positivity) h2
  linarith

/-! ### The sweep -/

/-- The sweep from the angle `θ₀` to the angle `θ₁`: a smooth function equal to `θ₀` for
`x ≤ -1/80`, to `θ₁` for `x ≥ 1/80`, and strictly monotone in between when `θ₀ ≠ θ₁`. -/
def sweep (θ₀ θ₁ x : ℝ) : ℝ :=
  (θ₀ + θ₁) / 2 + (θ₁ - θ₀) / 2 * turn (40 * x)

/-- The sweep is at its first angle for `x ≤ -1/80`. -/
theorem sweep_of_le (θ₀ θ₁ : ℝ) {x : ℝ} (h : x ≤ -(1 / 80)) : sweep θ₀ θ₁ x = θ₀ := by
  rw [sweep, turn_of_le (by linarith)]
  ring

/-- The sweep is at its last angle for `x ≥ 1/80`. -/
theorem sweep_of_ge (θ₀ θ₁ : ℝ) {x : ℝ} (h : 1 / 80 ≤ x) : sweep θ₀ θ₁ x = θ₁ := by
  rw [sweep, turn_of_ge (by linarith)]
  ring

/-- The sweep is smooth. -/
theorem contDiff_sweep (θ₀ θ₁ : ℝ) : ContDiff ℝ ∞ (sweep θ₀ θ₁) :=
  contDiff_const.add (contDiff_const.mul (contDiff_turn.comp (contDiff_const.mul contDiff_id)))

/-- The derivative of the sweep. -/
theorem hasDerivAt_sweep (θ₀ θ₁ x : ℝ) :
    HasDerivAt (sweep θ₀ θ₁) (20 * (θ₁ - θ₀) * deriv turn (40 * x)) x := by
  have hT : Differentiable ℝ turn := contDiff_turn.differentiable (by simp)
  have d1 : HasDerivAt (fun y : ℝ => 40 * y) 40 x := by
    simpa using (hasDerivAt_id x).const_mul (40 : ℝ)
  have e1 := (hT (40 * x)).hasDerivAt.comp x d1
  have key := (e1.const_mul ((θ₁ - θ₀) / 2)).const_add ((θ₀ + θ₁) / 2)
  refine key.congr_deriv ?_
  ring

/-- The sweep between two different angles has nonzero derivative for `|x| < 1/80`. -/
theorem deriv_sweep_ne_zero {θ₀ θ₁ : ℝ} (h : θ₀ ≠ θ₁) {x : ℝ} (hx : |x| < 1 / 80) :
    deriv (sweep θ₀ θ₁) x ≠ 0 := by
  rw [(hasDerivAt_sweep θ₀ θ₁ x).deriv]
  have h1 : 0 < deriv turn (40 * x) := by
    refine deriv_turn_pos ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 h.symm)) h1.ne'

/-- The sweep between two different angles is injective on `[-1/80, 1/80]`. -/
theorem eq_of_sweep_eq {θ₀ θ₁ : ℝ} (h : θ₀ ≠ θ₁) {x y : ℝ} (hx : |x| ≤ 1 / 80)
    (hy : |y| ≤ 1 / 80) (hxy : sweep θ₀ θ₁ x = sweep θ₀ θ₁ y) : x = y := by
  have h1 : turn (40 * x) = turn (40 * y) := by
    have h2 : (θ₁ - θ₀) / 2 * turn (40 * x) = (θ₁ - θ₀) / 2 * turn (40 * y) := by
      unfold sweep at hxy
      linarith
    exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.2 h.symm) two_ne_zero) h2
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  have h3 := strictMonoOn_turn.injOn (x₁ := 40 * x) (x₂ := 40 * y)
    ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ h1
  linarith

/-- The sweep stays between its two angles: it is a convex combination of them. -/
theorem sweep_eq_lineMap (θ₀ θ₁ x : ℝ) :
    sweep θ₀ θ₁ x = (1 - turn (40 * x)) / 2 * θ₀ + (1 + turn (40 * x)) / 2 * θ₁ := by
  rw [sweep]
  ring

/-- Near the end of the sweep, for `1/160 ≤ x`, the angle is within `|θ₁ - θ₀| (1 - 80 x) / 2`
of the last angle. -/
theorem abs_sweep_sub_le (θ₀ θ₁ : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 80) :
    |sweep θ₀ θ₁ x - θ₁| ≤ |θ₁ - θ₀| / 2 * (1 - 80 * x) := by
  have h1 : turn (40 * x) = 1 - (1 - smoothTransition (4 * (40 * x) - 1)) * (1 - 2 * (40 * x)) :=
    turn_of_nonneg (by linarith)
  have h2 := smoothTransition.nonneg (4 * (40 * x) - 1)
  have h3 := smoothTransition.le_one (4 * (40 * x) - 1)
  have h4 : sweep θ₀ θ₁ x - θ₁ = -((θ₁ - θ₀) / 2 * (1 - turn (40 * x))) := by
    rw [sweep]
    ring
  have h5 : 0 ≤ 1 - turn (40 * x) := by linarith [turn_le_one (40 * x)]
  have h6 : 1 - turn (40 * x) ≤ 1 - 80 * x := by
    rw [h1]
    nlinarith
  rw [h4, abs_neg, abs_mul, abs_div, abs_two, abs_of_nonneg h5]
  exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- Near the beginning of the sweep, for `x ≤ 0`, the angle is within
`|θ₁ - θ₀| (1 + 80 x) / 2` of the first angle. -/
theorem abs_sweep_sub_le' (θ₀ θ₁ : ℝ) {x : ℝ} (hx : x ≤ 0) (hx' : -(1 / 80) ≤ x) :
    |sweep θ₀ θ₁ x - θ₀| ≤ |θ₁ - θ₀| / 2 * (1 + 80 * x) := by
  have h := abs_sweep_sub_le θ₁ θ₀ (x := -x) (by linarith) (by linarith)
  have e : sweep θ₁ θ₀ (-x) = sweep θ₀ θ₁ x := by
    rw [sweep, sweep, show 40 * -x = -(40 * x) by ring, turn_neg]
    ring
  rw [e, abs_sub_comm θ₀ θ₁] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- The sweep stays between its two angles. -/
theorem sweep_mem_Icc {θ₀ θ₁ : ℝ} (h : θ₀ ≤ θ₁) (x : ℝ) :
    θ₀ ≤ sweep θ₀ θ₁ x ∧ sweep θ₀ θ₁ x ≤ θ₁ := by
  have h1 := turn_le_one (40 * x)
  have h2 := neg_one_le_turn (40 * x)
  rw [sweep]
  constructor <;> nlinarith

/-- The sweep stays between its two angles. -/
theorem sweep_mem_Icc' {θ₀ θ₁ : ℝ} (h : θ₁ ≤ θ₀) (x : ℝ) :
    θ₁ ≤ sweep θ₀ θ₁ x ∧ sweep θ₀ θ₁ x ≤ θ₀ := by
  have h1 := turn_le_one (40 * x)
  have h2 := neg_one_le_turn (40 * x)
  rw [sweep]
  constructor <;> nlinarith

/-- Two values of the sweep differ by at most the distance of its two angles. -/
theorem abs_sweep_sub_sweep_le (θ₀ θ₁ x y : ℝ) :
    |sweep θ₀ θ₁ x - sweep θ₀ θ₁ y| ≤ |θ₁ - θ₀| := by
  have h1 := abs_turn_le_one (40 * x)
  have h2 := abs_turn_le_one (40 * y)
  have h3 : |turn (40 * x) - turn (40 * y)| ≤ 2 := by
    have := abs_sub (turn (40 * x)) (turn (40 * y))
    linarith
  have e : sweep θ₀ θ₁ x - sweep θ₀ θ₁ y = (θ₁ - θ₀) * ((turn (40 * x) - turn (40 * y)) / 2) := by
    rw [sweep, sweep]
    ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_two]
  linarith

/-! ### The crossing of the band -/

/-- The crossing of the band with the angle function `Θ`: the curve of the plane whose angle in
the band is `Θ x` and whose height over the core of the band is `rise x`.  When `Θ` is constant
for `x ≤ -1/80` and for `x ≥ 1/80`, it comes up a leaf of the band below the core, turns into
the core, follows it while the angle changes, and leaves it up another leaf. -/
def crossing (Θ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  ((Θ x + π - 2 / 5 - π * shear (rise x)) / (2 * π), 1 / 2 + rise x)

/-- The crossing with a smooth angle function is smooth. -/
theorem contDiff_crossing {Θ : ℝ → ℝ} (hΘ : ContDiff ℝ ∞ Θ) : ContDiff ℝ ∞ (crossing Θ) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => shear (rise x) := contDiff_shear.comp contDiff_rise
  exact ((((hΘ.add contDiff_const).sub contDiff_const).sub
    (contDiff_const.mul h1)).div_const _).prodMk (contDiff_const.add contDiff_rise)

/-- Below the band the crossing is a vertical line. -/
theorem crossing_of_le {Θ : ℝ → ℝ} {θ₀ : ℝ} (hΘ : ∀ x, x ≤ -(1 / 80) → Θ x = θ₀) {x : ℝ}
    (h : x ≤ -(7 / 400)) : crossing Θ x = ((θ₀ - 2 / 5) / (2 * π), 1 / 2 + x) := by
  rw [crossing, hΘ x (by linarith), rise_of_le h, shear_of_le (by linarith)]
  congr 2
  ring

/-- Above the band the crossing is a vertical line. -/
theorem crossing_of_ge {Θ : ℝ → ℝ} {θ₁ : ℝ} (hΘ : ∀ x, 1 / 80 ≤ x → Θ x = θ₁) {x : ℝ}
    (h : 7 / 400 ≤ x) : crossing Θ x = ((θ₁ + π - 2 / 5) / (2 * π), 1 / 2 + x) := by
  rw [crossing, hΘ x (by linarith), rise_of_ge h, shear_of_ge (by linarith)]
  congr 2
  ring

/-- The derivative of the crossing. -/
theorem hasDerivAt_crossing {Θ : ℝ → ℝ} {Θ' x : ℝ} (hΘ : HasDerivAt Θ Θ' x) :
    HasDerivAt (crossing Θ)
      ((Θ' - π * (deriv shear (rise x) * deriv rise x)) / (2 * π), deriv rise x) x := by
  have hsh : Differentiable ℝ shear := contDiff_shear.differentiable (by simp)
  have hr : HasDerivAt rise (deriv rise x) x :=
    (contDiff_rise.differentiable (by simp) x).hasDerivAt
  have e1 := (hsh (rise x)).hasDerivAt.comp x hr
  have h1 := ((((hΘ.add_const π).sub_const (2 / 5)).sub (e1.const_mul π)).div_const (2 * π))
  exact h1.prodMk (hr.const_add (1 / 2))

/-- The velocity of a crossing vanishes nowhere, if the derivative of the angle function does
not vanish for `|x| < 1/80`. -/
theorem deriv_crossing_ne_zero {Θ : ℝ → ℝ} (hΘ : Differentiable ℝ Θ)
    (h : ∀ x, |x| < 1 / 80 → deriv Θ x ≠ 0) (x : ℝ) : deriv (crossing Θ) x ≠ 0 := by
  rw [(hasDerivAt_crossing (hΘ x).hasDerivAt).deriv]
  intro h0
  have h2 : deriv rise x = 0 := congrArg Prod.snd h0
  have h1 : (deriv Θ x - π * (deriv shear (rise x) * deriv rise x)) / (2 * π) = 0 :=
    congrArg Prod.fst h0
  rw [h2, mul_zero, mul_zero, sub_zero, div_eq_zero_iff] at h1
  have hx : (80 * x) ^ 2 ≤ 24 / 25 := by
    by_contra hx
    exact (deriv_rise_pos (not_le.1 hx)).ne' h2
  have hx' : |x| < 1 / 80 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rcases h1 with h1 | h1
  · exact h x hx' h1
  · exact absurd h1 (by positivity)

/-- The signed distance to the core of the band of a point of the crossing is the rise. -/
theorem offHalf_crossing (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 2) :
    offHalf (crossing Θ x).2 = rise x := by
  have h := lt_of_le_of_lt (abs_rise_le x) hx
  have h' := offHalf_of_abs_lt (x := 1 / 2 + rise x) (k := 0) (by
    rw [Int.cast_zero, zero_add, add_sub_cancel_left]
    exact h)
  rw [crossing, h']
  simp

/-- The crossing lies in the band for `|x| < 1/4`. -/
theorem crossing_mem_band (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 4) : crossing Θ x ∈ band := by
  rw [mem_band, offHalf_crossing Θ (by linarith)]
  exact lt_of_le_of_lt (abs_rise_le x) hx

/-- The angle of the crossing in the band is the angle function. -/
theorem bandAngle_crossing (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 2) :
    bandAngle (crossing Θ x) = Θ x := by
  rw [bandAngle, offHalf_crossing Θ hx, crossing]
  have := pi_ne_zero
  field_simp
  ring

/-- The transverse coordinate of the crossing in the band. -/
theorem bandMu_crossing (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 2) :
    bandMu (crossing Θ x) = sin (Θ x) + 1 / 40 * sin (π * rise x) := by
  rw [bandMu, bandAngle_crossing Θ hx, offHalf_crossing Θ hx]

/-- **The image of the crossing** under the map of the plane: the fold of the curve of the
cylinder with the angle `Θ x` and the transverse coordinate `sin (Θ x) + 1/40 sin (π rise x)`,
which is the sine curve while the rise vanishes and a leaf of the band while the angle is
constant. -/
theorem planeMap_crossing (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 4) :
    planeMap (crossing Θ x) =
      !₂[foldX (sin (Θ x) + 1 / 40 * sin (π * rise x)) (Θ x),
        foldY (sin (Θ x) + 1 / 40 * sin (π * rise x)) (Θ x)] := by
  rw [planeMap_of_mem_band (crossing_mem_band Θ hx), bandMu_crossing Θ (by linarith),
    bandAngle_crossing Θ (by linarith)]

/-- The height over the crossing is the lift of its angle. -/
theorem planeHeight_crossing (Θ : ℝ → ℝ) {x : ℝ} (hx : |x| < 1 / 4) :
    planeHeight (crossing Θ x) = lift (Θ x) := by
  rw [planeHeight_of_mem_band (crossing_mem_band Θ hx), bandAngle_crossing Θ (by linarith)]

/-! ### Vertical lines in the strip -/

/-- The coordinates modulo the integers of a point of a vertical line in the strip. -/
theorem offHalf_offInt_vertical (k n : ℤ) {a w : ℝ} (ha : |a| < 1 / 2) (hw : |w| < 1 / 2) :
    offHalf ((k : ℝ) + 1 / 2 + a) = a ∧ offInt ((n : ℝ) + w) = w := by
  constructor
  · rw [offHalf_of_abs_lt (k := k) (by rwa [add_sub_cancel_left])]
    ring
  · rw [offInt_of_abs_lt (k := n) (by rwa [add_sub_cancel_left])]
    ring

/-- **The image of a vertical line in the strip.**  On the vertical line at the signed distance
`a` from a half-integer, at the signed distance `w` from an integer height with `|w| ≤ 49/100`,
the map of the plane is the fold of the arch of base angle `2πa + 2/5`: this is the formula of
the strip, also on the two leaves of the band which the line follows. -/
theorem planeMap_vertical (k n : ℤ) {a w : ℝ} (ha : |a| < 1 / 30) (hw : |w| ≤ 49 / 100) :
    planeMap ((k : ℝ) + 1 / 2 + a, (n : ℝ) + w) =
      !₂[foldX (sin (2 * π * a + 2 / 5) + 1 / 40 * cos (π * w))
          (-((2 * π * a + 2 / 5) * turn (sin (π * w)))),
        foldY (sin (2 * π * a + 2 / 5) + 1 / 40 * cos (π * w))
          (-((2 * π * a + 2 / 5) * turn (sin (π * w))))] := by
  obtain ⟨h1, h2⟩ := offHalf_offInt_vertical k n (a := a) (w := w) (by linarith) (by linarith)
  set q : ℝ × ℝ := ((k : ℝ) + 1 / 2 + a, (n : ℝ) + w) with hq
  have e1 : stripMu q = sin (2 * π * a + 2 / 5) + 1 / 40 * cos (π * w) := by
    rw [stripMu, stripBase, hq, h1, h2]
  have e2 : stripAngle q = -((2 * π * a + 2 / 5) * turn (sin (π * w))) := by
    rw [stripAngle, stripBase, hq, h1, h2]
  by_cases hb : q ∈ band
  · have h3 : 1 / 100 ≤ |offHalf q.2| := by
      have h4 := abs_offInt_add_abs_offHalf q.2
      rw [hq] at h4
      simp only [h2] at h4
      rw [hq]
      linarith
    rw [planeMap_of_mem_band hb, (fold_band_eq_fold_strip hb h3).1,
      (fold_band_eq_fold_strip hb h3).2, e1, e2]
  · rw [planeMap_of_notMem_band hb, e1, e2]

/-- The height vanishes on the vertical lines in the strip, at signed distance at most `49/100`
from the integer heights. -/
theorem planeHeight_vertical (k n : ℤ) {a w : ℝ} (ha : |a| < 1 / 30) (hw : |w| ≤ 49 / 100) :
    planeHeight ((k : ℝ) + 1 / 2 + a, (n : ℝ) + w) = 0 := by
  obtain ⟨h1, h2⟩ := offHalf_offInt_vertical k n (a := a) (w := w) (by linarith) (by linarith)
  set q : ℝ × ℝ := ((k : ℝ) + 1 / 2 + a, (n : ℝ) + w) with hq
  by_cases hb : q ∈ band
  · have h3 : 1 / 100 ≤ |offHalf q.2| := by
      have h4 := abs_offInt_add_abs_offHalf q.2
      rw [hq] at h4
      simp only [h2] at h4
      rw [hq]
      linarith
    have hs : q ∈ strip := by
      rw [mem_strip, hq]
      simp only [h1]
      exact ha
    rw [planeHeight_of_mem_band hb, lift_bandAngle_eq_zero hb hs h3]
  · exact planeHeight_of_notMem_band hb

/-! ### Curves continued by a translation -/

/-- The curve which follows `c` for the parameters of `[-1/2, 1/2)` and is continued to all
parameters by the rule that the parameter `s + 1` gives the point of parameter `s` translated by
`w`. -/
def periodize (c : ℝ → ℝ × ℝ) (w : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  c (offInt s) + (round s : ℝ) • w

/-- The signed distance to the nearest integer lies in `[-1/2, 1/2)`. -/
theorem offInt_mem (s : ℝ) : -(1 / 2) ≤ offInt s ∧ offInt s < 1 / 2 := by
  have h1 := Int.floor_le (s + 1 / 2)
  have h2 := Int.lt_floor_add_one (s + 1 / 2)
  rw [offInt, round_eq]
  constructor <;> linarith

/-- The continuation of a curve obeys the rule of continuation: the parameter `s + 1` gives the
point of parameter `s` translated by `w`. -/
theorem periodize_add_one (c : ℝ → ℝ × ℝ) (w : ℝ × ℝ) (s : ℝ) :
    periodize c w (s + 1) = periodize c w s + w := by
  have h2 : offInt (s + 1) = offInt s := by simpa using offInt_add_intCast s 1
  rw [periodize, periodize, round_add_one, h2]
  push_cast
  rw [add_smul, one_smul, add_assoc]

/-- If the curve `c` already obeys the rule of continuation on the interval `(-1 + r, -r)` for
some `r ≥ 0`, its continuation is `c` itself, translated, on a neighbourhood of each interval
`[n - 1/2, n + 1/2]`. -/
theorem periodize_eq {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hc : ∀ x, -1 + r < x → x < -r → c (x + 1) = c x + w) {s : ℝ} {n : ℤ}
    (h : |s - n| < 1 - r) : periodize c w s = c (s - n) + (n : ℝ) • w := by
  have hx := offInt_mem s
  have h' := abs_lt.1 h
  unfold offInt at hx
  have h1 : round s - n < 2 := by
    have : ((round s - n : ℤ) : ℝ) < 2 := by
      push_cast
      linarith [hx.1, h'.2]
    exact_mod_cast this
  have h2 : -2 < round s - n := by
    have : ((-2 : ℤ) : ℝ) < ((round s - n : ℤ) : ℝ) := by
      push_cast
      linarith [hx.2, h'.1]
    exact_mod_cast this
  have h3 : round s = n ∨ round s = n + 1 ∨ round s = n - 1 := by omega
  rw [periodize, offInt]
  rcases h3 with h3 | h3 | h3
  · rw [h3]
  · have e : s - (n : ℝ) = s - (round s : ℝ) + 1 := by
      rw [h3]
      push_cast
      ring
    have hc' := hc (s - round s) (by linarith [hx.1]) (by linarith [h'.2])
    rw [e, hc', h3]
    push_cast
    rw [add_smul, one_smul]
    abel
  · have e : s - (round s : ℝ) = s - (n : ℝ) + 1 := by
      rw [h3]
      push_cast
      ring
    have hc' := hc (s - n) (by linarith [h'.1]) (by linarith [hx.2])
    rw [e, hc', h3]
    push_cast
    rw [sub_smul, one_smul]
    abel

/-- Near every parameter, the continuation of `c` is a translate of `c` after a shift of the
parameter. -/
theorem periodize_eventuallyEq {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hc : ∀ x, -1 + r < x → x < -r → c (x + 1) = c x + w) (s : ℝ) :
    periodize c w =ᶠ[𝓝 s] fun t => c (t - round s) + (round s : ℝ) • w := by
  have hx := offInt_mem s
  unfold offInt at hx
  have hopen : IsOpen {t : ℝ | |t - round s| < 1 - r} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : s ∈ {t : ℝ | |t - round s| < 1 - r} := by
    change |s - round s| < 1 - r
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  filter_upwards [hopen.mem_nhds hmem] with t ht
  exact periodize_eq hr0 hc ht

/-- The continuation of a smooth curve which obeys the rule of continuation on an interval
`(-1 + r, -r)` with `r < 1/2` is smooth. -/
theorem contDiff_periodize {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hc : ∀ x, -1 + r < x → x < -r → c (x + 1) = c x + w) (hcs : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (periodize c w) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have h1 : ContDiff ℝ ∞ fun t : ℝ => c (t - round s) + (round s : ℝ) • w :=
    (hcs.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact h1.contDiffAt.congr_of_eventuallyEq (periodize_eventuallyEq hr0 hr hc s)

/-- The velocity of the continuation of a curve. -/
theorem deriv_periodize {c : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hc : ∀ x, -1 + r < x → x < -r → c (x + 1) = c x + w) (s : ℝ) :
    deriv (periodize c w) s = deriv c (offInt s) := by
  rw [(periodize_eventuallyEq hr0 hr hc s).deriv_eq, deriv_add_const, deriv_comp_sub_const]
  rfl

/-- **Lifts of simple closed curves from one period.**  Let `c` be a smooth curve of the plane
which obeys the rule of continuation `c (x + 1) = c x + w` on an interval `(-1 + r, -r)`,
`r < 1/2`, for an integer vector `w`.  If on `[-1/2, 1/2)` the velocity of `c` vanishes nowhere,
`c` avoids the lattice, and no two of its points differ by a lattice vector, then the
continuation of `c` is the lift of a simple closed curve of the punctured torus which advances
by `w`. -/
theorem isPLoop_periodize {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hc : ∀ x, -1 + r < x → x < -r → c (x + 1) = c x + ((w.1 : ℝ), (w.2 : ℝ)))
    (hcs : ContDiff ℝ ∞ c) (hd : ∀ x, -(1 / 2) ≤ x → x < 1 / 2 → deriv c x ≠ 0)
    (hl : ∀ x, -(1 / 2) ≤ x → x < 1 / 2 → c x ∉ Skein.Punctured.lattice)
    (hinj : ∀ x y, -(1 / 2) ≤ x → x < 1 / 2 → -(1 / 2) ≤ y → y < 1 / 2 →
      c x - c y ∈ Skein.Punctured.lattice → x = y) :
    Skein.Punctured.IsPLoop (periodize c ((w.1 : ℝ), (w.2 : ℝ))) w := by
  have hw : ∀ n : ℤ, (n : ℝ) • (((w.1 : ℝ), (w.2 : ℝ)) : ℝ × ℝ) ∈ Skein.Punctured.lattice := by
    intro n
    rw [Int.cast_smul_eq_zsmul]
    exact Skein.Punctured.lattice.zsmul_mem ⟨w, rfl⟩ n
  refine ⟨contDiff_periodize hr0 hr hc hcs, periodize_add_one c _, fun s => ?_, fun s hs => ?_,
    fun s s' hs => ?_⟩
  · rw [deriv_periodize hr0 hr hc s]
    exact hd _ (offInt_mem s).1 (offInt_mem s).2
  · refine hl _ (offInt_mem s).1 (offInt_mem s).2 ?_
    have := Skein.Punctured.lattice.sub_mem hs (hw (round s))
    rwa [periodize, add_sub_cancel_right] at this
  · have h1 : c (offInt s) - c (offInt s') ∈ Skein.Punctured.lattice := by
      have := Skein.Punctured.lattice.add_mem
        (Skein.Punctured.lattice.sub_mem hs (hw (round s))) (hw (round s'))
      rw [periodize, periodize] at this
      convert this using 1
      abel
    have h2 := hinj _ _ (offInt_mem s).1 (offInt_mem s).2 (offInt_mem s').1 (offInt_mem s').2 h1
    refine ⟨round s' - round s, ?_⟩
    unfold offInt at h2
    push_cast
    linarith

/-! ### The crossing in the cross, and modulo the lattice -/

/-- A crossing whose two leaves are at distance less than `1/76` from the centre line of a
vertical strip lies in the cross of half-width `1/76`. -/
theorem crossing_mem_cross {Θ : ℝ → ℝ} {θ₀ θ₁ : ℝ} (hle : ∀ x, x ≤ -(1 / 80) → Θ x = θ₀)
    (hge : ∀ x, 1 / 80 ≤ x → Θ x = θ₁) {k₀ k₁ : ℤ} {a₀ a₁ : ℝ}
    (h₀ : (θ₀ - 2 / 5) / (2 * π) = k₀ + 1 / 2 + a₀)
    (h₁ : (θ₁ + π - 2 / 5) / (2 * π) = k₁ + 1 / 2 + a₁) (ha₀ : |a₀| < 1 / 76)
    (ha₁ : |a₁| < 1 / 76) (x : ℝ) : crossing Θ x ∈ Skein.Punctured.cross (1 / 76) := by
  rw [Skein.Punctured.mem_cross_iff_exists]
  by_cases h : |rise x| < 1 / 76
  · refine Or.inr ⟨0, ?_⟩
    rw [crossing, Int.cast_zero, zero_add, add_sub_cancel_left]
    exact h
  · rw [not_lt] at h
    have hx := h.trans (abs_rise_le x)
    refine Or.inl ?_
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg (rise_nonneg h0)] at h
      rw [abs_of_nonneg h0] at hx
      refine ⟨k₁, ?_⟩
      have e : (crossing Θ x).1 = (θ₁ + π - 2 / 5) / (2 * π) := by
        rw [crossing, hge x (by linarith), shear_of_ge (by linarith)]
        simp
      rw [e, h₁, add_sub_cancel_left]
      exact ha₁
    · rw [abs_of_nonpos (rise_nonpos h0)] at h
      rw [abs_of_nonpos h0] at hx
      refine ⟨k₀, ?_⟩
      have e : (crossing Θ x).1 = (θ₀ - 2 / 5) / (2 * π) := by
        rw [crossing, hle x (by linarith), shear_of_le (by linarith)]
        ring
      rw [e, h₀, add_sub_cancel_left]
      exact ha₀

/-- The rises of two numbers of `[-1/2, 1/2)` differ by an integer only if they are equal. -/
theorem rise_eq_of_sub_eq_intCast {x y : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x < 1 / 2)
    (hy : -(1 / 2) ≤ y) (hy' : y < 1 / 2) {n : ℤ} (h : (n : ℝ) = rise x - rise y) :
    rise x = rise y := by
  have h1 := abs_le.1 ((abs_rise_le x).trans (abs_le.2 ⟨hx, hx'.le⟩))
  have h2 := abs_le.1 ((abs_rise_le y).trans (abs_le.2 ⟨hy, hy'.le⟩))
  have hlt : ∀ {z : ℝ}, z < 1 / 2 → rise z < 1 / 2 := by
    intro z hz
    rcases le_total 0 z with h0 | h0
    · have := abs_rise_le z
      rw [abs_of_nonneg (rise_nonneg h0), abs_of_nonneg h0] at this
      linarith
    · linarith [rise_nonpos h0]
  have h3 := hlt hx'
  have h4 := hlt hy'
  have h5 : n < 1 := by
    have : (n : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      linarith [h2.1]
    exact_mod_cast this
  have h6 : -1 < n := by
    have : ((-1 : ℤ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith [h1.1]
    exact_mod_cast this
  have h7 : n = 0 := by omega
  rw [h7, Int.cast_zero] at h
  linarith

/-- Two points of one period of a crossing differ by a lattice vector only if they coincide,
when the angle function is injective on `[-1/80, 1/80]` and its values are less than a full turn
apart. -/
theorem eq_of_crossing_sub_mem_lattice {Θ : ℝ → ℝ}
    (hinj : ∀ x y, |x| ≤ 1 / 80 → |y| ≤ 1 / 80 → Θ x = Θ y → x = y)
    (hr : ∀ x y, |Θ x - Θ y| < 2 * π)
    {x y : ℝ} (hx : -(1 / 2) ≤ x) (hx' : x < 1 / 2) (hy : -(1 / 2) ≤ y) (hy' : y < 1 / 2)
    (hl : crossing Θ x - crossing Θ y ∈ Skein.Punctured.lattice) : x = y := by
  obtain ⟨m, n, hm, hn⟩ := Skein.Punctured.Cell.mem_lattice_iff.1 hl
  have hrise : rise x = rise y := by
    refine rise_eq_of_sub_eq_intCast hx hx' hy hy' (n := n) ?_
    rw [hn, crossing, crossing]
    simp
  by_cases h0 : rise x = 0
  · have hx0 := rise_eq_zero_iff.1 h0
    have hy0 := rise_eq_zero_iff.1 (hrise ▸ h0)
    have hxa : |x| ≤ 1 / 80 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hya : |y| ≤ 1 / 80 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hpi := pi_pos
    have e : (m : ℝ) = (Θ x - Θ y) / (2 * π) := by
      rw [hm, crossing, crossing, hrise]
      simp only [Prod.fst_sub]
      ring
    have hb := abs_lt.1 (hr x y)
    have h5 : m < 1 := by
      have : (m : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [e, div_lt_iff₀ (by positivity)]
        push_cast
        linarith [hb.2]
      exact_mod_cast this
    have h6 : -1 < m := by
      have : ((-1 : ℤ) : ℝ) < (m : ℝ) := by
        rw [e, lt_div_iff₀ (by positivity)]
        push_cast
        linarith [hb.1]
      exact_mod_cast this
    have h7 : m = 0 := by omega
    rw [h7, Int.cast_zero] at e
    have h8 : Θ x = Θ y := by
      have := (div_eq_zero_iff.1 e.symm).resolve_right (by positivity)
      linarith
    exact hinj x y hxa hya h8
  · exact eq_of_rise_eq hrise h0

end Skein.TwicePuncturedDisc.Plumbing
