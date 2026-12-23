/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormCurve

/-!
# The normalisation of the cup move at a wall: the finger and the wall

The finger of a cup move lies over the curve `s ↦ (cupFingerX s, s)`, which meets the wall
`x₀ = 0` at the two parameters `s² = 1/2`; the finger of the normal form, in the same parameter,
lies over `s ↦ (cupNormX (1/2) id s, cupNormY id s)` and meets the wall at the same two
parameters.  Both first coordinates have the sign of `1/2 - s²`, so at every time of the
straight-line homotopy (`Skein.cupNormCurve`) the finger meets the wall exactly there, and
transversally: the derivative of its first coordinate is `-s * (8 * (1 - u) + u / 4)`.  The
heights of the two wall points are `± ε * ((1 - u) * |s| / 2 + u / 2)`.

## Main statements

* `Skein.contDiff_cupFingerX`, `Skein.abs_cupFingerX_le`, `Skein.cupFingerX_of_le_sq`: the first
  coordinate of the old finger.
* `Skein.cupNormCurve_finger_zero_iff`, `Skein.deriv_cupNormCurve_finger_ne_zero`: the wall points
  of the finger at all times, and transversality there.
* `Skein.abs_cupNormLevel_finger_sub`, `Skein.abs_cupNormLevel_finger_le`: the heights of the two
  wall points are more than `1/2` apart and lie in `[-1/2, 1/2]`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-! ### The first coordinate of the old finger -/

theorem cupFingerX_eq (s : ℝ) : cupFingerX s = -capProfile (s ^ 2 - 1 / 2) := by
  have h : (1 : ℝ) / 2 - (s ^ 2 - 1 / 2) = 1 - s ^ 2 := by ring
  rw [cupFingerX, capProfile, h]
  ring

theorem contDiff_cupFingerX : ContDiff ℝ ∞ cupFingerX :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_id.pow 2)))).sub contDiff_const

theorem abs_cupFingerX_le (s : ℝ) : |cupFingerX s| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (1 - s ^ 2)
  have h2 := Real.smoothTransition.le_one (1 - s ^ 2)
  rw [cupFingerX, abs_le]
  constructor <;> linarith

/-- The old finger is the old strand where `s² ≥ 1`. -/
theorem cupFingerX_of_le_sq {s : ℝ} (h : 1 ≤ s ^ 2) : cupFingerX s = -1 := by
  rw [cupFingerX, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- At a wall point the first coordinate of the old finger has the derivative `-8 s`. -/
theorem hasDerivAt_cupFingerX {s : ℝ} (hs : s ^ 2 = 1 / 2) :
    HasDerivAt cupFingerX (-(8 * s)) s := by
  have hg : HasDerivAt (fun t : ℝ => t ^ 2 - 1 / 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).sub_const (1 / 2)
  have hR : DifferentiableAt ℝ (fun t : ℝ => capSlope (t ^ 2 - 1 / 2)) s :=
    (contDiff_capSlope.comp ((contDiff_id.pow 2).sub contDiff_const)).differentiable (by simp) s
  have h1 := (hg.mul hR.hasDerivAt).neg
  have h2 : cupFingerX =
      -((fun t : ℝ => t ^ 2 - 1 / 2) * fun t : ℝ => capSlope (t ^ 2 - 1 / 2)) := by
    funext t
    simp only [Pi.neg_apply, Pi.mul_apply]
    rw [cupFingerX_eq, mul_capSlope]
  rw [h2]
  refine h1.congr_deriv ?_
  have h0 : s ^ 2 - 1 / 2 = 0 := by linarith
  have h4 : capSlope 0 = 4 := by simp [capSlope]
  rw [h0, h4]
  ring

/-! ### The finger meets the wall at `s² = 1/2`, at all times -/

/-- The first coordinate of the finger of the normal form, where the blending function
vanishes. -/
theorem cupNormX_id_of_sq_le {s : ℝ} (h : s ^ 2 ≤ 4) :
    cupNormX (1 / 2) (fun s => s) s = (1 / 2 - s ^ 2) / 8 := by
  rw [cupNormX, cupNormBlend_of_sq_le h]
  ring

/-- At all times the finger of the straight-line homotopy meets the wall exactly at
the two parameters `s² = 1/2`. -/
theorem cupNormCurve_finger_zero_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s) u s 0 = 0 ↔
      s ^ 2 = 1 / 2 := by
  rw [cupNormCurve_apply_zero]
  have key : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro a b ha hb
    rcases le_total a b with hab | hab
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hab)]
  have h4 := cupNormBlend_nonneg s
  have h5 := cupNormBlend_le_one s
  rcases lt_trichotomy (s ^ 2) (1 / 2) with h | h | h
  · have h1 : 0 < cupFingerX s := by
      rw [cupFingerX_eq]
      exact neg_pos.2 (capProfile_neg (by linarith))
    have h2 : 0 < cupNormX (1 / 2) (fun s => s) s := by
      rw [cupNormX_id_of_sq_le (by linarith)]
      linarith
    exact ⟨fun h0 => absurd h0 (key _ _ h1 h2).ne', fun h0 => absurd h0 h.ne⟩
  · have h1 : cupFingerX s = 0 := by
      rw [cupFingerX_eq, show s ^ 2 - 1 / 2 = 0 by linarith, capProfile_zero, neg_zero]
    have h2 : cupNormX (1 / 2) (fun s => s) s = 0 := by
      rw [cupNormX_id_of_sq_le (by linarith)]
      linarith
    exact ⟨fun _ => h, fun _ => by rw [h1, h2]; ring⟩
  · have h1 : 0 < -cupFingerX s := by
      rw [cupFingerX_eq, neg_neg]
      exact capProfile_pos (by linarith)
    have h2 : 0 < -cupNormX (1 / 2) (fun s => s) s := by
      have h6 : 0 ≤ (1 - cupNormBlend s) * ((s ^ 2 - 1 / 2) / 8) :=
        mul_nonneg (by linarith) (by linarith)
      rw [cupNormX]
      by_cases h0 : cupNormBlend s = 0
      · rw [h0]
        linarith
      · have h7 : 0 < cupNormBlend s := lt_of_le_of_ne h4 (Ne.symm h0)
        linarith
    have h3 := key _ _ h1 h2
    exact ⟨fun h0 => absurd h0 (by linarith), fun h0 => absurd h0 h.ne'⟩

/-- At all times the finger of the straight-line homotopy is transverse to the wall at
its two wall points. -/
theorem deriv_cupNormCurve_finger_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ^ 2 = 1 / 2) :
    deriv (fun s' => cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s)
      (cupNormY fun s => s) u s' 0) s ≠ 0 := by
  have hη : cupNormBlend s = 0 := cupNormBlend_of_sq_le (by linarith)
  have hid : DifferentiableAt ℝ (fun s : ℝ => s) s := differentiableAt_id
  have h1 := hasDerivAt_cupNormX (1 / 2) hid
  have h2 : HasDerivAt
      (fun s' => (1 - u) * cupFingerX s' + u * cupNormX (1 / 2) (fun s => s) s') _ s :=
    ((hasDerivAt_cupFingerX hs).const_mul (1 - u)).add (h1.const_mul u)
  simp only [cupNormCurve_apply_zero]
  rw [h2.deriv, deriv_cupNormBlend_of_eq_zero hη, hη]
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have h3 : (1 - u) * -(8 * s) + u * (-(0 * (1 + (1 / 2 - s ^ 2) / 8)) -
      (1 - 0) * (s * deriv (fun s : ℝ => s) s / 4)) = -s * (8 * (1 - u) + u / 4) := by
    rw [deriv_id'']
    ring
  rw [h3]
  exact mul_ne_zero (neg_ne_zero.2 hs0) (by linarith [hu.1, hu.2])

/-! ### The heights of the two wall points -/

/-- The height of the finger of the normal form at its upper wall point. -/
theorem cupNormLevel_finger_of_pos {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1 / 2) (h0 : 0 < s) :
    cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) u s =
      ε * ((1 - u) * s / 2 + u / 2) := by
  have hη : cupNormBlend s = 0 := cupNormBlend_of_sq_le (by linarith)
  have h1 : Real.smoothTransition (3 / 2 - s ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [cupNormLevel, cupNormHeight, cupNormFingerHeight, hη, h1, capCoord_eq_one h0 hs.ge]
  rcases hε with rfl | rfl
  · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring

/-- The height of the finger of the normal form at its lower wall point. -/
theorem cupNormLevel_finger_of_neg {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1 / 2) (h0 : s < 0) :
    cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) u s =
      ε * ((1 - u) * s / 2 - u / 2) := by
  have hη : cupNormBlend s = 0 := cupNormBlend_of_sq_le (by linarith)
  have h1 : Real.smoothTransition (3 / 2 - s ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [cupNormLevel, cupNormHeight, cupNormFingerHeight, hη, h1, capCoord_eq_neg_one h0 hs.ge]
  rcases hε with rfl | rfl
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    ring
  · rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    ring

/-- At all times the two wall points of the finger are more than `1/2` apart in
height. -/
theorem abs_cupNormLevel_finger_sub {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {s s' : ℝ} (hs : s ^ 2 = 1 / 2) (hs' : s' ^ 2 = 1 / 2)
    (hne : s ≠ s') :
    1 / 2 < |cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) u s -
      cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) u s'| := by
  have hsum : s' = -s := by
    have h1 : (s - s') * (s + s') = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)
    linarith
  have key : ∀ t : ℝ, t ^ 2 = 1 / 2 → 0 < t → 1 / 2 < (1 - u) * t + u := by
    intro t ht ht0
    have ht1 : 1 / 2 < t := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ht1.le), hu.1]
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  rcases lt_or_gt_of_ne hs0 with h0 | h0
  · have h0' : 0 < s' := by linarith
    rw [cupNormLevel_finger_of_neg hε u hs h0, cupNormLevel_finger_of_pos hε u hs' h0', hsum]
    have h1 := key (-s) (by rw [neg_sq]; exact hs) (by linarith)
    rcases hε with rfl | rfl
    · rw [show (1 : ℝ) * ((1 - u) * s / 2 - u / 2) - 1 * ((1 - u) * -s / 2 + u / 2) =
        -((1 - u) * -s + u) by ring, abs_neg]
      exact h1.trans_le (le_abs_self _)
    · rw [show (-1 : ℝ) * ((1 - u) * s / 2 - u / 2) - -1 * ((1 - u) * -s / 2 + u / 2) =
        (1 - u) * -s + u by ring]
      exact h1.trans_le (le_abs_self _)
  · have h0' : s' < 0 := by linarith
    rw [cupNormLevel_finger_of_pos hε u hs h0, cupNormLevel_finger_of_neg hε u hs' h0', hsum]
    have h1 := key s hs h0
    rcases hε with rfl | rfl
    · rw [show (1 : ℝ) * ((1 - u) * s / 2 + u / 2) - 1 * ((1 - u) * -s / 2 - u / 2) =
        (1 - u) * s + u by ring]
      exact h1.trans_le (le_abs_self _)
    · rw [show (-1 : ℝ) * ((1 - u) * s / 2 + u / 2) - -1 * ((1 - u) * -s / 2 - u / 2) =
        -((1 - u) * s + u) by ring, abs_neg]
      exact h1.trans_le (le_abs_self _)

/-- At all times the two wall points of the finger have heights in `[-1/2, 1/2]`. -/
theorem abs_cupNormLevel_finger_le {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ^ 2 = 1 / 2) :
    |cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) u s| ≤ 1 / 2 := by
  have hs1 : |s| ≤ 1 := abs_le_of_sq_le_sq (by rw [hs]; norm_num) zero_le_one
  obtain ⟨hs2, hs3⟩ := abs_le.1 hs1
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have h1 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hs3)
  have h2 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hs2)
  rcases lt_or_gt_of_ne hs0 with h0 | h0
  · rw [cupNormLevel_finger_of_neg hε u hs h0, abs_le]
    rcases hε with rfl | rfl <;> constructor <;> nlinarith [hu.1, hu.2]
  · rw [cupNormLevel_finger_of_pos hε u hs h0, abs_le]
    rcases hε with rfl | rfl <;> constructor <;> nlinarith [hu.1, hu.2]

end Skein
