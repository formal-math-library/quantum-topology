/-
Turn paths that are straight at the middle of a letter, and their switch.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Model
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingStrand

/-!
# Straight crossings

At the time `(1 + x) / 2` of a letter the path `crossPath h` is at `-x + h x i` for `|x| ≤ 1 / 2`:
the two strands then move along straight lines of the picture at the heights given by `h`.  For
`h = -1` it is joined to the half circle of a generator, for `h = 1` to that of an inverse, and
the profile of the twist at a crossing circle carries the first to a path joined to the second.

## Main definitions

* `SeibergWitten.TorsionSide.crossPath`: the straightened paths.
* `SeibergWitten.TorsionSide.switchedHeight`: the heights after the twist.
* `SeibergWitten.TorsionSide.straightStep`, `switchedStep`: a straight crossing and its switch.

## Main results

* `SeibergWitten.TorsionSide.isStepPath_crossPath`: they are paths of exchanging steps.
* `SeibergWitten.TorsionSide.crossPath_segment_exp`, `crossPath_segment_switched`: the segments.
-/

open Kirby.CrossingCircle Braid
open scoped ContDiff

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The cut-off of the height of a crossing: `1` for `|x| ≤ 1 / 2` and `0` for `1 ≤ |x|`. -/
def crossCutoff (x : ℝ) : ℝ := (1 - switchProfile x) / 2

/-- The path that is at `-x + h x i` at the time `(1 + x) / 2` near the middle. -/
def crossPath (h : ℝ → ℝ) (s : ℝ) : ℂ :=
  -(clampProfile (2 * s - 1) : ℂ) +
    ((crossCutoff (2 * s - 1) * h (2 * s - 1) : ℝ) : ℂ) * Complex.I

/-- The heights of the first strand after the twist in a box of width `1 / 32`. -/
def switchedHeight (x : ℝ) : ℝ := -switchProfile (32 * x)

/-- The switched height is smooth. -/
theorem contDiff_switchedHeight : ContDiff ℝ ∞ switchedHeight :=
  (contDiff_switchProfile.comp (contDiff_const.mul contDiff_id)).neg

/-- At the crossing the switched height is `1`. -/
theorem switchedHeight_zero : switchedHeight 0 = 1 := by
  rw [switchedHeight, switchProfile_of_abs_le (by norm_num), neg_neg]

/-- The cut-off is not negative. -/
theorem crossCutoff_nonneg (x : ℝ) : 0 ≤ crossCutoff x := by
  have := abs_le.1 (abs_switchProfile_le_one x)
  rw [crossCutoff]
  linarith

/-- Near the middle the cut-off is `1`. -/
theorem crossCutoff_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : crossCutoff x = 1 := by
  rw [crossCutoff, switchProfile_of_abs_le hx]
  norm_num

/-- Away from the middle the cut-off is `0`. -/
theorem crossCutoff_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : crossCutoff x = 0 := by
  rw [crossCutoff, switchProfile_of_one_le hx]
  norm_num

/-- The square under the root of the clamped profile dominates the square of the argument. -/
theorem sq_le_clampDenom (x : ℝ) :
    x ^ 2 ≤ 1 + Real.smoothTransition ((x ^ 2 - 1 / 4) / (3 / 4)) * (x ^ 2 - 1) := by
  have h0 := Real.smoothTransition.nonneg ((x ^ 2 - 1 / 4) / (3 / 4))
  have h1 := Real.smoothTransition.le_one ((x ^ 2 - 1 / 4) / (3 / 4))
  rcases le_or_gt (x ^ 2) 1 with h | h
  · nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
    linarith

/-- The clamped profile lies between `-1` and `1`. -/
theorem abs_clampProfile_le_one (x : ℝ) : |clampProfile x| ≤ 1 := by
  rw [clampProfile, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_clampDenom x)

/-- The clamped profile vanishes at `0` alone. -/
theorem clampProfile_eq_zero {x : ℝ} (hx : clampProfile x = 0) : x = 0 := by
  by_contra h
  rw [clampProfile, div_eq_zero_iff] at hx
  exact (hx.resolve_left h |> Real.sqrt_eq_zero'.1 |>.trans_lt' (by
    have := sq_le_clampDenom x
    have : 0 < x ^ 2 := by positivity
    linarith)).false

/-- The real part of a straightened path. -/
theorem crossPath_re (h : ℝ → ℝ) (s : ℝ) : (crossPath h s).re = -clampProfile (2 * s - 1) := by
  simp [crossPath]

/-- The imaginary part of a straightened path. -/
theorem crossPath_im (h : ℝ → ℝ) (s : ℝ) :
    (crossPath h s).im = crossCutoff (2 * s - 1) * h (2 * s - 1) := by
  simp [crossPath]

/-- Near the middle the path is straight. -/
theorem crossPath_of_abs_le (h : ℝ → ℝ) {s : ℝ} (hs : |2 * s - 1| ≤ 1 / 2) :
    crossPath h s = ((1 - 2 * s : ℝ) : ℂ) + (h (2 * s - 1) : ℂ) * Complex.I := by
  rw [crossPath, clampProfile_of_abs_le hs, crossCutoff_of_abs_le hs, one_mul]
  push_cast
  ring

/-- Outside the letter the path is at its ends. -/
theorem crossPath_of_notMem {h : ℝ → ℝ} {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    crossPath h s = if s ≤ 0 then 1 else -1 := by
  rcases hs with hs | hs
  · have h1 : 1 ≤ |2 * s - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [crossPath, crossCutoff_of_one_le h1, clampProfile_of_one_le h1,
      abs_of_nonpos (by linarith), div_neg, div_self (by linarith), if_pos hs]
    simp
  · have h1 : 1 ≤ |2 * s - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
    rw [crossPath, crossCutoff_of_one_le h1, clampProfile_of_one_le h1,
      abs_of_nonneg (by linarith), div_self (by linarith), if_neg (by linarith)]
    simp

/-- The strands are one above the other at the middle alone. -/
theorem eq_half_of_crossPath_re {h : ℝ → ℝ} {s : ℝ} (hs : (crossPath h s).re = 0) :
    s = 1 / 2 := by
  rw [crossPath_re, neg_eq_zero] at hs
  linarith [clampProfile_eq_zero hs]

/-- The straightened paths exchange the pair if their height at the crossing is not `0`. -/
theorem isStepPath_crossPath {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (h0 : h 0 ≠ 0) :
    IsStepPath true (crossPath h) := by
  have hx : ContDiff ℝ ∞ fun s : ℝ => 2 * s - 1 :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨?_, fun s hs' => ?_, fun s hs' => ?_, fun s e => ?_, fun s => ?_⟩
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_clampProfile.comp hx)).neg).add
      ((Complex.ofRealCLM.contDiff.comp
        (((contDiff_const.sub (contDiff_switchProfile.comp hx)).div_const _).mul
          (hs.comp hx))).mul contDiff_const)
  · rw [crossPath_of_notMem (.inl hs'), if_pos hs']
  · rw [crossPath_of_notMem (.inr hs'), if_neg (by linarith)]
    rfl
  · have hs' : s = 1 / 2 := eq_half_of_crossPath_re (by rw [e, Complex.zero_re])
    subst hs'
    rw [crossPath_of_abs_le h (by norm_num)] at e
    exact h0 (by simpa using congrArg Complex.im e)
  · rw [crossPath_re, abs_neg]
    exact abs_clampProfile_le_one _

/-- A letter drawn straight, at the heights of a generator. -/
@[simps]
def straightStep {n : ℕ} (i : Fin (n - 1)) : BraidStep n :=
  ⟨i, true, crossPath fun _ => -1, isStepPath_crossPath contDiff_const (by norm_num)⟩

/-- A straight letter after the twist of its box. -/
@[simps]
def switchedStep {n : ℕ} (i : Fin (n - 1)) : BraidStep n :=
  ⟨i, true, crossPath switchedHeight,
    isStepPath_crossPath contDiff_switchedHeight (by rw [switchedHeight_zero]; norm_num)⟩

/-- The straight crossing of height `-1` resp. `1` is joined to the half circle of a generator
resp. of an inverse. -/
theorem crossPath_segment_exp (b : Bool) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (1 - a) • Complex.exp (turnAngle b s * Complex.I) +
      a • crossPath (fun _ => bif b then -1 else 1) s ≠ 0 := by
  intro e
  rcases le_or_gt s 0 with hs | hs
  · rw [exp_turnAngle_of_nonpos b hs, crossPath_of_notMem (.inl hs), if_pos hs, ← add_smul,
      sub_add_cancel, one_smul] at e
    exact one_ne_zero e
  rcases le_or_gt 1 s with hs1 | hs1
  · rw [exp_turnAngle_of_one_le b hs1, crossPath_of_notMem (.inr hs1), if_neg (by linarith),
      ← add_smul, sub_add_cancel, one_smul] at e
    exact neg_ne_zero.2 one_ne_zero e
  have hsin : 0 < Real.sin (Real.pi * Real.smoothTransition s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos hs))
      (by nlinarith [Real.pi_pos, Real.smoothTransition.lt_one_of_lt_one hs1])
  rcases ha.2.eq_or_lt with rfl | ha1
  · simp only [sub_self, zero_smul, one_smul, zero_add] at e
    exact (isStepPath_crossPath contDiff_const (by cases b <;> norm_num)).ne_zero s e
  have him := congrArg Complex.im e
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.exp_ofReal_mul_I_im,
    crossPath_im, Complex.zero_im] at him
  have hcut := crossCutoff_nonneg (2 * s - 1)
  cases b <;> simp only [turnAngle, cond_false, cond_true, neg_mul, Real.sin_neg] at him <;>
    nlinarith [mul_pos (sub_pos.2 ha1) hsin, mul_nonneg ha.1 hcut]

/-- The switched crossing is joined to the straight one of height `1`. -/
theorem crossPath_segment_switched {a : ℝ} (s : ℝ) :
    (1 - a) • crossPath (fun _ => 1) s + a • crossPath switchedHeight s ≠ 0 := by
  intro e
  have hre := congrArg Complex.re e
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, crossPath_re, Complex.zero_re] at hre
  have hs : s = 1 / 2 := eq_half_of_crossPath_re (h := fun _ => 1)
    (by rw [crossPath_re]; linarith)
  subst hs
  have him := congrArg Complex.im e
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, crossPath_im, Complex.zero_im] at him
  norm_num [switchedHeight_zero, crossCutoff_of_abs_le] at him

/-- The straight letter is joined to the half circle of its generator. -/
theorem joined_straightStep {n : ℕ} (i : Fin (n - 1)) :
    (BraidStep.ofLetter (i, true)).Joined (straightStep i) :=
  ⟨rfl, rfl, fun _ ha s => crossPath_segment_exp true ha s⟩

/-- The switched letter is joined to the straight one of height `1`. -/
theorem joined_switchedStep {n : ℕ} (i : Fin (n - 1)) :
    BraidStep.Joined
      ⟨i, true, crossPath fun _ => 1, isStepPath_crossPath contDiff_const one_ne_zero⟩
      (switchedStep i) :=
  ⟨rfl, rfl, fun _ _ s => crossPath_segment_switched s⟩

/-- The straight letter of height `1` is joined to the half circle of an inverse generator. -/
theorem joined_straightStep_inv {n : ℕ} (i : Fin (n - 1)) :
    (BraidStep.ofLetter (i, false)).Joined
      ⟨i, true, crossPath fun _ => 1, isStepPath_crossPath contDiff_const one_ne_zero⟩ :=
  ⟨rfl, rfl, fun _ ha s => crossPath_segment_exp false ha s⟩

end SeibergWitten.TorsionSide

end
