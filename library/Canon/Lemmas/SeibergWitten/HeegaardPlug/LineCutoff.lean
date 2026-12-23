/-
A function that cuts off the lines behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineDomain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutting off the lines behind the pages

The lines behind the pages have the coordinates `(z, t)`. We cut them off shortly before they end,
and far from the curve, by a function of `im z` and `t`.

## Main result

* `SeibergWitten.HeegaardPlug.exists_lineCutoff`: this function.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A function on the lines behind the pages with compact support, which is one near the curve until
shortly before the end of the lines, and does not increase behind the pages. -/
theorem exists_lineCutoff {δ μ D : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) : ∃ φ : ℝ × ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧ (∀ q, φ q ∈ Icc 0 1) ∧ (∀ q : ℝ × ℝ, D - 3 / 4 * μ ≤ q.2 → φ q = 0) ∧
      (∃ C : Set (ℝ × ℝ), IsCompact C ∧
        (∀ q ∈ C, (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) D) ∧ ∀ q ∉ C, φ q = 0) ∧
      (∀ q : ℝ × ℝ, 0 ≤ q.2 → q.2 ≤ D - μ → |q.1| < δ / 2 * Real.exp (-2 * q.2 / μ) → φ q = 1) ∧
      ∀ q : ℝ × ℝ, 0 < q.2 → fderiv ℝ φ q (0, 1) ≤ 0 := by
  let η := Real.smoothTransition
  let φ (q : ℝ × ℝ) : ℝ := η (4 * (D - q.2) / μ - 3) * η (2 * q.2 / δ + 1) *
    (1 - η (4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) / δ ^ 2 - 2))
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff
  have h0 (x : ℝ) : 0 ≤ η x := Real.smoothTransition.nonneg x
  have h1 (x : ℝ) : η x ≤ 1 := Real.smoothTransition.le_one x
  have hφ : ContDiff ℝ ∞ φ := by
    refine ((hη.comp ?_).mul (hη.comp ?_)).mul (contDiff_const.sub (hη.comp ?_)) <;> fun_prop
  refine ⟨φ, hφ, fun q => ⟨?_, ?_⟩, fun q hq => ?_, ?_, fun q h2 h3 h4 => ?_, fun q hq => ?_⟩
  · exact mul_nonneg (mul_nonneg (h0 _) (h0 _)) (sub_nonneg.2 (h1 _))
  · exact mul_le_one₀ (mul_le_one₀ (h1 _) (h0 _) (h1 _)) (sub_nonneg.2 (h1 _))
      (sub_le_self _ (h0 _))
  · have h2 : η (4 * (D - q.2) / μ - 3) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_iff₀ hμ]
      linarith)
    simp [φ, h2]
  · refine ⟨Prod.snd ⁻¹' Icc (-(δ / 2)) (D - 3 / 4 * μ) ∩
      {q | 4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) ≤ 3 * δ ^ 2}, ?_, fun q hq => ?_,
        fun q hq => ?_⟩
    · refine ((isCompact_Icc (a := -δ) (b := δ)).prod (isCompact_Icc (a := -(δ / 2))
        (b := D - 3 / 4 * μ))).of_isClosed_subset ((isClosed_Icc.preimage continuous_snd).inter
          (isClosed_le (by fun_prop) continuous_const)) fun q hq => ⟨?_, hq.1⟩
      have h2 : 4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) ≤ 3 * δ ^ 2 := hq.2
      refine abs_le.1 (abs_le_of_sq_le_sq ?_ hδ.le)
      nlinarith [mul_nonneg (sq_nonneg q.1) (Real.exp_pos (4 * q.2 / μ)).le]
    · have h2 : Real.exp (2 * max q.2 0 / μ) ^ 2 ≤ 1 + Real.exp (4 * q.2 / μ) := by
        rw [← Real.exp_nat_mul]
        rcases le_total q.2 0 with h2 | h2
        · rw [max_eq_right h2]
          simp [(Real.exp_pos _).le]
        · rw [max_eq_left h2]
          refine le_add_of_nonneg_of_le zero_le_one (Real.exp_le_exp.2 (le_of_eq ?_))
          push_cast
          ring
      have h3 : |q.1| * Real.exp (2 * max q.2 0 / μ) < δ := by
        refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
        rw [mul_pow, sq_abs]
        have h3 : 4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) ≤ 3 * δ ^ 2 := hq.2
        nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg q.1), sq_pos_of_pos hδ]
      refine ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ?_⟩
      have h4 : -2 * max q.2 0 / μ = -(2 * max q.2 0 / μ) := by ring
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
      rwa [h4, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    · rcases lt_or_ge q.2 (-(δ / 2)) with h2 | h2
      · have h3 : η (2 * q.2 / δ + 1) = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hδ]
          linarith)
        simp [φ, h3]
      rcases le_or_gt q.2 (D - 3 / 4 * μ) with h3 | h3
      · have h4 : η (4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) / δ ^ 2 - 2) = 1 := by
          refine Real.smoothTransition.one_of_one_le ?_
          have h5 : ¬4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) ≤ 3 * δ ^ 2 :=
            fun h => hq ⟨⟨h2, h3⟩, h⟩
          rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
          linarith
        simp [φ, h4]
      · have h4 : η (4 * (D - q.2) / μ - 3) = 0 := Real.smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos, div_le_iff₀ hμ]
          linarith)
        simp [φ, h4]
  · have h5 : η (4 * (D - q.2) / μ - 3) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hμ]
      linarith)
    have h6 : η (2 * q.2 / δ + 1) = 1 := Real.smoothTransition.one_of_one_le
      (le_add_of_nonneg_left (by positivity))
    have h7 : η (4 * q.1 ^ 2 * (1 + Real.exp (4 * q.2 / μ)) / δ ^ 2 - 2) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have h8 : -2 * q.2 / μ = -(2 * q.2 / μ) := by ring
      rw [h8, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at h4
      have h9 := pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul] at h9
      have h10 : ((2 : ℕ) : ℝ) * (2 * q.2 / μ) = 4 * q.2 / μ := by
        push_cast
        ring
      have h11 : 1 ≤ Real.exp (4 * q.2 / μ) := Real.one_le_exp (by positivity)
      rw [h10] at h9
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg q.1)]
    simp [φ, h5, h6, h7]
  · have h2 : AntitoneOn (fun t => φ (q.1, t)) (Ioi 0) := by
      intro t ht t' ht' htt
      have h2 (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : η (2 * s / δ + 1) = 1 :=
        Real.smoothTransition.one_of_one_le
          (le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two (le_of_lt hs)) hδ.le))
      simp only [φ, h2 t ht, h2 t' ht', mul_one]
      refine mul_le_mul (Real.smoothTransition.monotone ?_) (sub_le_sub_left
        (Real.smoothTransition.monotone ?_) _) (sub_nonneg.2 (h1 _)) (h0 _) <;> gcongr
    have h3 : HasDerivAt (fun t => φ (q.1, t)) (fderiv ℝ φ q (0, 1)) q.2 :=
      (hφ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
    have h4 := h2.derivWithin_nonpos (x := q.2)
    rwa [derivWithin_of_isOpen isOpen_Ioi hq, h3.deriv] at h4

end SeibergWitten.HeegaardPlug
