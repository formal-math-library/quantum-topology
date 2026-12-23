/-
A disc folded into half a ring.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Folding a disc into half a ring

A disc of radius `2` lies on the inner side of the upper half of the ring between the radii `2` and
`4`.  Moving points vertically pushes it into this half ring: the outer side and both ends of the
half ring stay, and the free lower half circle of the disc is folded onto the upper one.

## Main definitions and results

* `StatementNotions.FrontSurgery.fold`, `StatementNotions.FrontSurgery.unfold`: the folding and its
  inverse.
* `StatementNotions.FrontSurgery.fold_of_norm_eq_two`: the free half circle is folded up.
-/

open Complex Set

noncomputable section

namespace StatementNotions.FrontSurgery

/-- Half the length of the vertical chord over `x` of the disc of radius `2`. -/
def halfChord (x : ℝ) : ℝ :=
  √(4 - x ^ 2)

theorem halfChord_nonneg (x : ℝ) : 0 ≤ halfChord x :=
  Real.sqrt_nonneg _

theorem halfChord_le_two (x : ℝ) : halfChord x ≤ 2 :=
  Real.sqrt_le_iff.2 ⟨zero_le_two, by nlinarith [sq_nonneg x]⟩

theorem halfChord_eq_zero {x : ℝ} (hx : 4 ≤ x ^ 2) : halfChord x = 0 :=
  Real.sqrt_eq_zero_of_nonpos (by linarith)

theorem halfChord_sq {x : ℝ} (hx : x ^ 2 ≤ 4) : halfChord x ^ 2 = 4 - x ^ 2 :=
  Real.sq_sqrt (by linarith)

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- A disc of radius `2` with half a ring round it. -/
def pluggedRing : Set ℂ :=
  {z | ‖z‖ ≤ 4 ∧ (0 ≤ z.im ∨ ‖z‖ ≤ 2)}

/-- The upper half of the ring between the radii `2` and `4`. -/
def halfRing : Set ℂ :=
  {z | 0 ≤ z.im ∧ 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4}

/-- The disc is folded into the half ring by moving points upwards. -/
def fold (z : ℂ) : ℂ :=
  ⟨z.re, z.im + max 0 (3 - z.im) * (2 * halfChord z.re / (3 + halfChord z.re))⟩

/-- The disc is unfolded by moving points downwards. -/
def unfold (z : ℂ) : ℂ :=
  ⟨z.re, z.im - max 0 (3 - z.im) * (2 * halfChord z.re / (3 - halfChord z.re))⟩

theorem continuous_fold : Continuous fold := by
  have h : Continuous fun z : ℂ => halfChord z.re := by unfold halfChord; fun_prop
  have : Continuous fun z : ℂ => ((z.re,
      z.im + max 0 (3 - z.im) * (2 * halfChord z.re / (3 + halfChord z.re))) : ℝ × ℝ) :=
    Complex.continuous_re.prodMk (Complex.continuous_im.add
      ((continuous_const.max (continuous_const.sub Complex.continuous_im)).mul
        ((continuous_const.mul h).div (continuous_const.add h) fun z => by
          linarith [halfChord_nonneg z.re])))
  exact Complex.equivRealProdCLM.symm.continuous.comp this

/-- Over the chord, heights up to `3` are moved affinely. -/
theorem three_sub_im_fold {z : ℂ} (h : z.im ≤ 3) :
    (3 - (fold z).im) * (3 + halfChord z.re) = (3 - z.im) * (3 - halfChord z.re) := by
  have := halfChord_nonneg z.re
  have h3 : 3 + halfChord z.re ≠ 0 := by linarith
  simp only [fold, max_eq_right (sub_nonneg.2 h)]
  field_simp
  ring

theorem three_sub_im_unfold {z : ℂ} (h : z.im ≤ 3) :
    (3 - (unfold z).im) * (3 - halfChord z.re) = (3 - z.im) * (3 + halfChord z.re) := by
  have := halfChord_le_two z.re
  have h3 : 3 - halfChord z.re ≠ 0 := by linarith
  simp only [unfold, max_eq_right (sub_nonneg.2 h)]
  field_simp
  ring

theorem fold_of_three_le {z : ℂ} (h : 3 ≤ z.im) : fold z = z :=
  Complex.ext rfl (by simp [fold, max_eq_left (sub_nonpos.2 h)])

theorem unfold_of_three_le {z : ℂ} (h : 3 ≤ z.im) : unfold z = z :=
  Complex.ext rfl (by simp [unfold, max_eq_left (sub_nonpos.2 h)])

theorem fold_of_four_le {z : ℂ} (h : 4 ≤ z.re ^ 2) : fold z = z :=
  Complex.ext rfl (by simp [fold, halfChord_eq_zero h])

theorem unfold_of_four_le {z : ℂ} (h : 4 ≤ z.re ^ 2) : unfold z = z :=
  Complex.ext rfl (by simp [unfold, halfChord_eq_zero h])

theorem im_fold_le {z : ℂ} (h : z.im ≤ 3) : (fold z).im ≤ 3 := by
  have h0 := halfChord_nonneg z.re
  have h2 := halfChord_le_two z.re
  by_contra hc
  push Not at hc
  nlinarith [three_sub_im_fold h,
    mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 3 - halfChord z.re)]

theorem im_unfold_le {z : ℂ} (h : z.im ≤ 3) : (unfold z).im ≤ 3 := by
  have h0 := halfChord_nonneg z.re
  have h2 := halfChord_le_two z.re
  by_contra hc
  push Not at hc
  nlinarith [three_sub_im_unfold h,
    mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 3 + halfChord z.re)]

theorem unfold_fold (z : ℂ) : unfold (fold z) = z := by
  rcases le_total 3 z.im with h | h
  · rw [fold_of_three_le h, unfold_of_three_le h]
  refine Complex.ext rfl ?_
  have h0 := halfChord_nonneg z.re
  have h2 := halfChord_le_two z.re
  have h1 := three_sub_im_fold h
  have h3 := three_sub_im_unfold (im_fold_le h)
  rw [show (fold z).re = z.re from rfl, h1] at h3
  linarith [mul_right_cancel₀ (by linarith : 3 - halfChord z.re ≠ 0) h3]

theorem fold_unfold (z : ℂ) : fold (unfold z) = z := by
  rcases le_total 3 z.im with h | h
  · rw [unfold_of_three_le h, fold_of_three_le h]
  refine Complex.ext rfl ?_
  have h0 := halfChord_nonneg z.re
  have h1 := three_sub_im_unfold h
  have h3 := three_sub_im_fold (im_unfold_le h)
  rw [show (unfold z).re = z.re from rfl, h1] at h3
  linarith [mul_right_cancel₀ (by linarith : 3 + halfChord z.re ≠ 0) h3]

theorem fold_injective : Function.Injective fold :=
  Function.LeftInverse.injective unfold_fold

theorem fold_mem {z : ℂ} (hz : z ∈ pluggedRing) : fold z ∈ halfRing := by
  obtain ⟨h4, h⟩ := hz
  have hn := norm_sq_eq z
  have hf := norm_sq_eq (fold z)
  rw [show (fold z).re = z.re from rfl] at hf
  have h16 : ‖z‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg z]
  rcases le_total 4 (z.re ^ 2) with hre | hre
  · rw [fold_of_four_le hre]
    have h2 : 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg z.im]
    refine ⟨?_, h2, h4⟩
    rcases h with h | h
    · exact h
    · have : z.im ^ 2 = 0 := by nlinarith [norm_nonneg z, sq_nonneg z.im]
      exact (pow_eq_zero_iff two_ne_zero |>.1 this).ge
  rcases le_total 3 z.im with h3 | h3
  · rw [fold_of_three_le h3]
    exact ⟨by linarith, by nlinarith [norm_nonneg z, sq_nonneg z.re], h4⟩
  have h0 := halfChord_nonneg z.re
  have h2 := halfChord_le_two z.re
  have hs := halfChord_sq hre
  have hlow : -halfChord z.re ≤ z.im := by
    rcases h with h | h
    · linarith
    · refine neg_le.1 (le_of_sq_le_sq ?_ h0)
      nlinarith [norm_nonneg z]
  have hup : halfChord z.re ≤ (fold z).im := by
    have := three_sub_im_fold h3
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ z.im + halfChord z.re)
      (by linarith : 0 ≤ 3 - halfChord z.re)]
  have htop := im_fold_le h3
  exact ⟨h0.trans hup, by nlinarith [norm_nonneg (fold z)], by nlinarith [norm_nonneg (fold z)]⟩

theorem unfold_mem {z : ℂ} (hz : z ∈ halfRing) : unfold z ∈ pluggedRing := by
  obtain ⟨h, h2', h4⟩ := hz
  have hn := norm_sq_eq z
  have hf := norm_sq_eq (unfold z)
  rw [show (unfold z).re = z.re from rfl] at hf
  rcases le_total 4 (z.re ^ 2) with hre | hre
  · rw [unfold_of_four_le hre]
    exact ⟨h4, Or.inl h⟩
  rcases le_total 3 z.im with h3 | h3
  · rw [unfold_of_three_le h3]
    exact ⟨h4, Or.inl h⟩
  have h0 := halfChord_nonneg z.re
  have h2 := halfChord_le_two z.re
  have hs := halfChord_sq hre
  have hlow : halfChord z.re ≤ z.im := le_of_sq_le_sq (by nlinarith) h
  have hup : -halfChord z.re ≤ (unfold z).im := by
    have := three_sub_im_unfold h3
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ z.im - halfChord z.re)
      (by linarith : 0 ≤ 3 + halfChord z.re)]
  have htop := im_unfold_le h3
  refine ⟨by nlinarith [norm_nonneg (unfold z)], ?_⟩
  rcases le_total 0 (unfold z).im with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by nlinarith [norm_nonneg (unfold z)])

/-- The outer side of the half ring stays. -/
theorem fold_of_norm_eq_four {z : ℂ} (h : ‖z‖ = 4) (h0 : 0 ≤ z.im) : fold z = z := by
  rcases le_total 4 (z.re ^ 2) with hre | hre
  · exact fold_of_four_le hre
  · have hn := norm_sq_eq z
    rw [h] at hn
    exact fold_of_three_le (by nlinarith)

/-- The ends of the half ring stay. -/
theorem fold_of_im_eq_zero {z : ℂ} (h : z.im = 0) (h2 : 2 ≤ ‖z‖) : fold z = z := by
  have hn := norm_sq_eq z
  rw [h] at hn
  exact fold_of_four_le (by nlinarith)

/-- Only the outer side goes to the outer side. -/
theorem eq_fold_of_norm_fold_eq_four {z : ℂ} (hz : z ∈ pluggedRing) (h : ‖fold z‖ = 4) :
    fold z = z :=
  fold_injective (fold_of_norm_eq_four h (fold_mem hz).1)

/-- **The free half circle is folded up.** -/
theorem fold_of_norm_eq_two {z : ℂ} (h : ‖z‖ = 2) (h0 : z.im ≤ 0) :
    fold z = (starRingEnd ℂ) z := by
  have hn := norm_sq_eq z
  rw [h] at hn
  have h1 := halfChord_nonneg z.re
  have hs := halfChord_sq (by nlinarith [sq_nonneg z.im] : z.re ^ 2 ≤ 4)
  have him : z.im = -halfChord z.re := by nlinarith
  refine Complex.ext rfl ?_
  have := three_sub_im_fold (by linarith : z.im ≤ 3)
  rw [Complex.conj_im]
  rw [him] at this ⊢
  have h3 : (3 : ℝ) + halfChord z.re ≠ 0 := by linarith
  have := mul_right_cancel₀ h3
    (this.trans (by ring : _ = (3 - halfChord z.re) * (3 + halfChord z.re)))
  linarith

end StatementNotions.FrontSurgery

end
