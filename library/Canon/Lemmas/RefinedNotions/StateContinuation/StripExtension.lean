import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuation of a function with a shift equation to higher strips

Let `F` be holomorphic on the strip `0 < Im w < Q` with `F (w + iβ) = (1 - exp (2πβw)) F w`, and let
it grow there like `exp (2π (Im w - Q / 2) Re w)` to the right and be bounded to the left.  Then it
continues to all strips `0 < Im w < Q + k Re β` with the same equation and the same growth.

## Main definitions

* `RefinedNotions.StateContinuation.HasGrowth`

## Main results

* `RefinedNotions.StateContinuation.exists_extension`
-/

noncomputable section

open Complex Filter Topology
open scoped Real

namespace RefinedNotions.StateContinuation

/-- On the strip `a ≤ Im w ≤ c` the function is bounded to the left and grows at most like
`exp (2π (Im w - Q / 2) Re w)` to the right. -/
def HasGrowth (Q : ℝ) (F : ℂ → ℂ) (a c : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.im → w.im ≤ c →
    ‖F w‖ ≤ C * Real.exp (2 * π * max w.re 0 * (w.im - Q / 2))

variable {Q : ℝ} {F : ℂ → ℂ} {a c : ℝ}

/-- A translation of the positive part. -/
theorem abs_max_add_sub_le (x y : ℝ) : |max (x + y) 0 - max x 0| ≤ |y| := by
  have h := abs_max_sub_max_le_abs (x + y) x 0
  rwa [add_sub_cancel_left] at h

/-- The growth after a translation of the argument. -/
theorem HasGrowth.exists_add (h : HasGrowth Q F a c) (z : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ,
    a ≤ w.im + z.im → w.im + z.im ≤ c →
      ‖F (w + z)‖ ≤ C * Real.exp (2 * π * max w.re 0 * (w.im + z.im - Q / 2)) := by
  obtain ⟨C, hC0, hC⟩ := h
  set B : ℝ := max |a - Q / 2| |c - Q / 2|
  refine ⟨C * Real.exp (2 * π * (|z.re| * B)), by positivity, fun w h1 h2 => ?_⟩
  refine (hC (w + z) (by simpa using h1) (by simpa using h2)).trans ?_
  rw [mul_assoc C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
  simp only [add_re, add_im]
  have h3 : |w.im + z.im - Q / 2| ≤ B := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have := neg_abs_le (a - Q / 2)
      linarith [le_max_left |a - Q / 2| |c - Q / 2|]
    · have := le_abs_self (c - Q / 2)
      linarith [le_max_right |a - Q / 2| |c - Q / 2|]
  have h4 : (max (w.re + z.re) 0 - max w.re 0) * (w.im + z.im - Q / 2) ≤ |z.re| * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_max_add_sub_le _ _) h3 (abs_nonneg _) (abs_nonneg _)
  nlinarith [Real.pi_pos]

/-- The factor of the shift equation grows like an exponential to the right. -/
theorem exists_norm_one_sub_exp_le {β : ℂ} (hβ : 0 ≤ β.re) (z : ℂ) (a c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℂ, a ≤ w.im → w.im ≤ c →
      ‖1 - exp (2 * π * β * (w + z))‖ ≤ C * Real.exp (2 * π * max w.re 0 * β.re) := by
  set B : ℝ := 2 * π * ((β * z).re + |β.im| * max |a| |c|)
  refine ⟨1 + Real.exp B, by positivity, fun w h1 h2 => ?_⟩
  have h3 : |w.im| ≤ max |a| |c| := abs_le_max_abs_abs h1 h2
  have h4 : ‖exp (2 * π * β * (w + z))‖ ≤ Real.exp B * Real.exp (2 * π * max w.re 0 * β.re) := by
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : (2 * π * β * (w + z)).re = 2 * π * (β.re * w.re - β.im * w.im + (β * z).re) := by
      rw [show (2 * π * β * (w + z) : ℂ) = ((2 * π : ℝ) : ℂ) * (β * w + β * z) by push_cast; ring,
        re_ofReal_mul, add_re, mul_re β w]
    have h5 : -(β.im * w.im) ≤ |β.im| * max |a| |c| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have h6 : β.re * w.re ≤ max w.re 0 * β.re := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hβ
    rw [e]
    nlinarith [Real.pi_pos]
  have h7 : 1 ≤ Real.exp (2 * π * max w.re 0 * β.re) := by
    refine Real.one_le_exp ?_
    have := le_max_right w.re 0
    positivity
  calc _ ≤ ‖(1 : ℂ)‖ + ‖exp (2 * π * β * (w + z))‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

/-- **Continuation by a shift equation.** -/
theorem exists_extension {β : ℂ} (hβ : 0 < β.re) (hβQ : β.re < Q)
    (hF : ∀ w : ℂ, 0 < w.im → w.im < Q → DifferentiableAt ℂ F w)
    (hE : ∀ w : ℂ, 0 < w.im → w.im + β.re < Q → F (w + β * I) = (1 - exp (2 * π * β * w)) * F w)
    (hg : ∀ δ > 0, HasGrowth Q F δ (Q - δ)) (k : ℕ) :
    ∃ G : ℂ → ℂ, (∀ w : ℂ, 0 < w.im → w.im < Q + k * β.re → DifferentiableAt ℂ G w) ∧
      (∀ w : ℂ, w.im < Q → G w = F w) ∧
      (∀ w : ℂ, 0 < w.im → w.im + β.re < Q + k * β.re →
        G (w + β * I) = (1 - exp (2 * π * β * w)) * G w) ∧
      ∀ δ > 0, HasGrowth Q G δ (Q + k * β.re - δ) := by
  induction k with
  | zero => exact ⟨F, by simpa using hF, fun _ _ => rfl, by simpa using hE, by simpa using hg⟩
  | succ k ih =>
    obtain ⟨G, hG, hGF, hGE, hGg⟩ := ih
    have hk : 0 ≤ k * β.re := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) * β.re = k * β.re + β.re := by push_cast; ring
    set T : ℂ → ℂ := fun w => (1 - exp (2 * π * β * (w + -(β * I)))) * G (w + -(β * I)) with hT
    have him : ∀ w : ℂ, (w + -(β * I)).im = w.im - β.re := fun w => by simp [sub_eq_add_neg]
    have hTG : ∀ w : ℂ, β.re < w.im → w.im < Q + k * β.re → T w = G w := fun w h1 h2 => by
      have h := hGE (w + -(β * I)) (by rw [him]; linarith) (by rw [him]; linarith)
      rw [neg_add_cancel_right] at h
      exact h.symm
    obtain ⟨K, hKG, hKT⟩ : ∃ K : ℂ → ℂ, (∀ w : ℂ, w.im < Q + k * β.re → K w = G w) ∧
        ∀ w : ℂ, β.re < w.im → K w = T w := by
      classical
      refine ⟨fun w => if w.im < Q + k * β.re then G w else T w, fun w h => if_pos h, fun w h => ?_⟩
      by_cases h' : w.im < Q + k * β.re
      · exact (if_pos h').trans (hTG w h h').symm
      · exact if_neg h'
    refine ⟨K, fun w h1 h2 => ?_, fun w h => (hKG w (by linarith)).trans (hGF w h),
      fun w h1 h2 => ?_, fun δ hδ => ?_⟩
    · rcases lt_or_ge w.im (Q + k * β.re) with h | h
      · refine (hG w h1 h).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with v hv
        exact hKG v hv
      · rw [hk1] at h2
        have h3 : DifferentiableAt ℂ T w := by
          refine DifferentiableAt.mul (by fun_prop) ?_
          exact DifferentiableAt.comp (g := G) (f := fun w => w + -(β * I)) w
            (hG _ (by rw [him]; linarith) (by rw [him]; linarith)) (by fun_prop)
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds
          (show β.re < w.im by linarith)] with v hv
        exact hKT v hv
    · rw [hk1] at h2
      rw [hKG w (by linarith), hKT _ (by simpa using h1), hT]
      simp
    · have hm := lt_min hδ (sub_pos.2 hβQ)
      set δ' : ℝ := min δ (Q - β.re) / 2 with hδ'
      have hd1 : δ' < δ := by linarith [min_le_left δ (Q - β.re)]
      have hd2 : δ' ≤ (Q - β.re) / 2 := by linarith [min_le_right δ (Q - β.re)]
      obtain ⟨C₁, hC₁0, hC₁⟩ := hGg δ' (by positivity)
      obtain ⟨C₂, hC₂0, hC₂⟩ := HasGrowth.exists_add ⟨C₁, hC₁0, hC₁⟩ (-(β * I))
      obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_one_sub_exp_le hβ.le (-(β * I)) δ
        (Q + (k + 1 : ℕ) * β.re)
      refine ⟨max C₁ (C₃ * C₂), le_max_of_le_left hC₁0, fun w h1 h2 => ?_⟩
      rw [hk1] at h2 hC₃
      have hexp : 0 ≤ Real.exp (2 * π * max w.re 0 * (w.im - Q / 2)) := (Real.exp_pos _).le
      rcases le_or_gt w.im (Q + k * β.re - δ') with h | h
      · rw [hKG w (by linarith)]
        exact (hC₁ w (hd1.le.trans h1) h).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp)
      · have h5 : (-(β * I)).im = -β.re := by simp
        have h6 := hC₂ w (by rw [h5]; linarith) (by rw [h5]; linarith)
        have h7 := hC₃ w h1 (by linarith)
        rw [hKT w (by linarith), hT, norm_mul]
        calc _ ≤ (C₃ * Real.exp (2 * π * max w.re 0 * β.re)) *
              (C₂ * Real.exp (2 * π * max w.re 0 * (w.im + (-(β * I)).im - Q / 2))) :=
              mul_le_mul h7 h6 (norm_nonneg _) (by positivity)
          _ = C₃ * C₂ * Real.exp (2 * π * max w.re 0 * (w.im - Q / 2)) := by
              rw [mul_mul_mul_comm, ← Real.exp_add, h5]
              congr 2
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hexp

end RefinedNotions.StateContinuation

end
