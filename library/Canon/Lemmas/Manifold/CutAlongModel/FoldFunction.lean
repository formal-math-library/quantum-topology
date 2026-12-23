/-
A function that folds the two ends of the line onto the whole line.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.SmoothTransitionConcave
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The fold of the line

A smooth odd function of the line which is the identity far out, and carries each of the half-lines
`t ≥ 1` and `t ≤ -1` diffeomorphically onto a half-line from the origin.

## Main definitions

* `Manifold.lineLevel`: an even function that rises away from the ends of the half-lines.
* `Manifold.lineFold`: the fold.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace Manifold

/-- An even function of the line with the value zero at the points `-1` and `1`, which rises from
them outward to the value one. -/
def lineLevel (t : ℝ) : ℝ :=
  2 * smoothTransition (t ^ 2 / 2) - 1

/-- The fold of the line. -/
def lineFold (t : ℝ) : ℝ :=
  t * lineLevel t

/-- The level is smooth. -/
theorem contDiff_lineLevel : ContDiff ℝ ∞ lineLevel :=
  (contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_id.pow 2).div_const 2))).sub
    contDiff_const

/-- Far out it is one. -/
theorem lineLevel_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : lineLevel t = 1 := by
  have h : 1 ≤ t ^ 2 / 2 := by
    rw [← sq_abs]
    nlinarith
  rw [lineLevel, smoothTransition.one_of_one_le h]
  norm_num

/-- On the half-lines the level is not negative. -/
theorem lineLevel_nonneg {t : ℝ} (ht : 1 ≤ |t|) : 0 ≤ lineLevel t := by
  have h1 : 1 / 2 ≤ t ^ 2 / 2 := by
    rw [← sq_abs]
    nlinarith
  have h2 := smoothTransition.monotone h1
  rw [smoothTransition_half] at h2
  rw [lineLevel]
  linarith

/-- At their ends it is zero. -/
theorem lineLevel_of_abs_eq {t : ℝ} (ht : |t| = 1) : lineLevel t = 0 := by
  rw [lineLevel, ← sq_abs, ht, one_pow, smoothTransition_half]
  norm_num

/-- The fold is smooth. -/
theorem contDiff_lineFold : ContDiff ℝ ∞ lineFold :=
  contDiff_id.mul contDiff_lineLevel

/-- It is odd. -/
theorem lineFold_neg (t : ℝ) : lineFold (-t) = -lineFold t := by
  simp [lineFold, lineLevel]

/-- It vanishes at the end of the right half-line. -/
theorem lineFold_one : lineFold 1 = 0 := by
  rw [lineFold, lineLevel_of_abs_eq abs_one, mul_zero]

/-- Far out it is the identity. -/
theorem lineFold_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : lineFold t = t := by
  rw [lineFold, lineLevel_of_two_le ht, mul_one]

/-- The derivative of the fold. -/
theorem deriv_lineFold (t : ℝ) : deriv lineFold t = lineLevel t + t * deriv lineLevel t := by
  have h := (hasDerivAt_id t).mul (contDiff_lineLevel.differentiable (by simp) t).hasDerivAt
  exact h.deriv.trans (by simp)

/-- It rises on the two half-lines. -/
theorem deriv_lineFold_pos {t : ℝ} (ht : 1 ≤ |t|) : 0 < deriv lineFold t := by
  have h1 : 1 / 2 ≤ t ^ 2 / 2 := by
    rw [← sq_abs]
    nlinarith
  have hs : HasDerivAt smoothTransition (deriv smoothTransition (t ^ 2 / 2)) (t ^ 2 / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have he : deriv lineLevel t = 2 * t * deriv smoothTransition (t ^ 2 / 2) := by
    have h := ((hs.comp t (((hasDerivAt_id t).pow 2).div_const 2)).const_mul 2).sub_const 1
    refine h.deriv.trans ?_
    simp
    ring
  rw [deriv_lineFold, he]
  rcases lt_or_ge (t ^ 2 / 2) 1 with h | h
  · have h3 := smoothTransition.deriv_pos_of_mem_Ioo (by linarith) h
    have h4 : 0 < t ^ 2 := by linarith
    have h5 := lineLevel_nonneg ht
    have := mul_pos h4 h3
    linarith
  · have h3 : 0 ≤ deriv smoothTransition (t ^ 2 / 2) := smoothTransition.monotone.deriv_nonneg
    have h4 : lineLevel t = 1 := by
      rw [lineLevel, smoothTransition.one_of_one_le h]
      norm_num
    have := mul_nonneg (sq_nonneg t) h3
    linarith

/-- It increases on the right half-line. -/
theorem strictMonoOn_lineFold : StrictMonoOn lineFold (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1) contDiff_lineFold.continuous.continuousOn fun t ht => by
    rw [interior_Ici] at ht
    exact deriv_lineFold_pos (ht.le.trans (le_abs_self t))

/-- On the two half-lines the function has the sign of its argument. -/
theorem lineFold_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ lineFold t :=
  lineFold_one ▸ strictMonoOn_lineFold.monotoneOn self_mem_Ici ht ht

/-- **Two points of the half-lines with one value** are equal, or are the two ends. -/
theorem eq_or_of_lineFold_eq {s t : ℝ} (hs : 1 ≤ |s|) (ht : 1 ≤ |t|)
    (h : lineFold s = lineFold t) : s = t ∨ lineFold s = 0 := by
  have key : ∀ {u v : ℝ}, 1 ≤ u → v ≤ -1 → lineFold u = lineFold v → lineFold u = 0 :=
    fun {u v} hu hv huv => by
      have h1 := lineFold_nonneg hu
      have h2 := lineFold_nonneg (t := -v) (by linarith)
      rw [lineFold_neg] at h2
      linarith
  rcases le_abs.1 hs with hs | hs <;> rcases le_abs.1 ht with ht | ht
  · exact Or.inl (strictMonoOn_lineFold.injOn hs ht h)
  · exact Or.inr (key hs (by linarith) h)
  · exact Or.inr (h.trans (key ht (by linarith) h.symm))
  · refine Or.inl (neg_injective (strictMonoOn_lineFold.injOn hs ht ?_))
    rw [lineFold_neg, lineFold_neg, h]

/-- On the half-lines the function vanishes at their ends alone. -/
theorem lineFold_eq_zero_iff {t : ℝ} (ht : 1 ≤ |t|) : lineFold t = 0 ↔ |t| = 1 := by
  constructor
  · intro h
    rcases le_abs.1 ht with ht | ht
    · rw [← strictMonoOn_lineFold.injOn self_mem_Ici ht (lineFold_one.trans h.symm), abs_one]
    · have := strictMonoOn_lineFold.injOn self_mem_Ici ht
        (lineFold_one.trans (by rw [lineFold_neg, h, neg_zero]))
      rw [← abs_neg, ← this, abs_one]
  · intro h
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · exact lineFold_one
    · rw [lineFold_neg, lineFold_one, neg_zero]

/-- The half-lines go onto the line. -/
theorem exists_lineFold_eq (u : ℝ) : ∃ t, 1 ≤ |t| ∧ lineFold t = u := by
  have key : ∀ v : ℝ, 0 ≤ v → ∃ t, 1 ≤ t ∧ lineFold t = v := fun v hv => by
    have h2 : lineFold (v + 2) = v + 2 := lineFold_of_two_le ((by linarith : (2 : ℝ) ≤ v + 2).trans
      (le_abs_self _))
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ v + 2)
      contDiff_lineFold.continuous.continuousOn
      (show v ∈ Icc _ _ from ⟨lineFold_one.trans_le hv, by linarith⟩)
    exact ⟨t, ht.1, h⟩
  rcases le_total 0 u with h | h
  · obtain ⟨t, ht, e⟩ := key u h
    exact ⟨t, ht.trans (le_abs_self t), e⟩
  · obtain ⟨t, ht, e⟩ := key (-u) (by linarith)
    exact ⟨-t, by rw [abs_neg]; exact ht.trans (le_abs_self t), by rw [lineFold_neg, e, neg_neg]⟩

end Manifold

end
