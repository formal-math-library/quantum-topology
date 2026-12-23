import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cutoffs with small logarithmic slope

For `ε > 0` the function `slowCutoff ε` equals `1` up to `ε * exp (-ε⁻¹)`, vanishes from `ε` on,
and in between its derivative times the argument is at most `2 * ε`. Blending a function that
vanishes at `0` into a linear one with such a cutoff changes the derivative only by the blend of
the two derivatives and an error of the order of `ε`.
-/

noncomputable section

open Real Filter Set
open scoped ContDiff Topology

namespace Canon

/-- The cutoff: `1` near `0` and before, `0` from `ε` on, slow in the logarithm of the argument. -/
def slowCutoff (ε t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else smoothTransition (ε * (log ε - log t))

variable {ε t : ℝ}

lemma slowCutoff_nonneg : 0 ≤ slowCutoff ε t := by
  unfold slowCutoff; split_ifs <;> simp [smoothTransition.nonneg]

lemma slowCutoff_le_one : slowCutoff ε t ≤ 1 := by
  unfold slowCutoff; split_ifs <;> simp [smoothTransition.le_one]

/-- The radius up to which the cutoff is one. -/
def slowRadius (ε : ℝ) : ℝ := ε * exp (-ε⁻¹)

lemma slowRadius_pos (hε : 0 < ε) : 0 < slowRadius ε := mul_pos hε (exp_pos _)

lemma slowRadius_lt (hε : 0 < ε) : slowRadius ε < ε :=
  mul_lt_of_lt_one_right hε (exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 hε)))

lemma slowCutoff_eq_one (hε : 0 < ε) (h : t ≤ slowRadius ε) : slowCutoff ε t = 1 := by
  unfold slowCutoff
  split_ifs with h0
  · rfl
  refine smoothTransition.one_of_one_le ?_
  have hl : log t ≤ log ε - ε⁻¹ := by
    have e := log_le_log (not_le.1 h0) h
    rwa [slowRadius, log_mul hε.ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg] at e
  have := mul_inv_cancel₀ hε.ne'
  nlinarith

lemma slowCutoff_eq_zero (hε : 0 < ε) (h : ε ≤ t) : slowCutoff ε t = 0 := by
  unfold slowCutoff
  rw [if_neg (not_le.2 (hε.trans_le h))]
  exact smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.2 (log_le_log hε h)))

lemma contDiff_slowCutoff (hε : 0 < ε) : ContDiff ℝ ∞ (slowCutoff ε) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t (slowRadius ε) with h | h
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds h) fun s hs => slowCutoff_eq_one hε (le_of_lt hs))
  have ht : 0 < t := (slowRadius_pos hε).trans_le h
  have hg : ContDiffAt ℝ ∞ (fun s => ε * (log ε - log s)) t :=
    contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_log.2 ht.ne'))
  refine (smoothTransition.contDiff.contDiffAt.comp t hg).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => ?_)
  simp only [slowCutoff, if_neg (not_le.2 (show (0 : ℝ) < s from hs))]
  rfl

/-- The derivative times the argument is small. -/
lemma abs_mul_deriv_slowCutoff_le (hε : 0 < ε) (ht : 0 ≤ t) :
    |t * deriv (slowCutoff ε) t| ≤ 2 * ε := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using hε.le
  have hd : HasDerivAt (slowCutoff ε)
      (deriv smoothTransition (ε * (log ε - log t)) * (ε * -t⁻¹)) t := by
    refine ((((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_log ht.ne').const_sub _).const_mul ε))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => ?_)
    simp only [slowCutoff, if_neg (not_le.2 (show (0 : ℝ) < s from hs))]
    rfl
  rw [hd.deriv]
  calc |t * (deriv smoothTransition (ε * (log ε - log t)) * (ε * -t⁻¹))|
      = ε * |deriv smoothTransition (ε * (log ε - log t))| := by
        rw [show t * (deriv smoothTransition (ε * (log ε - log t)) * (ε * -t⁻¹)) =
          -(ε * deriv smoothTransition (ε * (log ε - log t))) by field_simp]
        rw [abs_neg, abs_mul, abs_of_pos hε]
    _ ≤ ε * 2 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨by
        linarith [smoothTransition.monotone.deriv_nonneg
          (x := ε * (log ε - log t))], deriv_smoothTransition_le_two _⟩) hε.le
    _ = 2 * ε := mul_comm _ _

end Canon
