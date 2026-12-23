import Canon.Other.Proofs.Lemmas.Analysis.SignedSquareRoot
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The ratio of two functions with the same simple zeros

By the lemma of Hadamard the quotient of two smooth functions of one variable with the same simple
zeros extends to a smooth function without zeros.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon

/-- A smooth function is near a zero a smooth multiple of the distance to it. -/
lemma exists_eventuallyEq_sub_mul {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {c : ℝ} (hc : c ∈ s) (h0 : f c = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F c = deriv f c ∧ f =ᶠ[𝓝 c] fun x => (x - c) * F x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs c hc
  let χ : ContDiffBump c := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hglob : ContDiff ℝ ∞ fun x => χ x * f x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Metric.ball c ε
    · exact χ.contDiffAt.mul (hf.contDiffAt (hs.mem_nhds (hball hx)))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have : x ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, not_le]
        rw [Metric.mem_ball, not_lt] at hx
        exact lt_of_lt_of_le (half_lt_self hε) hx
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds this] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have heq : (fun x => χ x * f x) =ᶠ[𝓝 c] f := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    simp [hx]
  obtain ⟨k, hk, -, hkeq⟩ := exists_eq_add_sq_mul hglob c
  refine ⟨fun x => deriv f c + (x - c) * k x,
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul hk), by simp, ?_⟩
  filter_upwards [heq] with x hx
  rw [← hx, hkeq x, heq.deriv_eq, h0, mul_zero, zero_add]
  ring

/-- The quotient of two functions with the same simple zeros and the same sign extends to a smooth
positive function. -/
theorem exists_pos_ratio {f k : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hk : ContDiffOn ℝ ∞ k s) (hsign : ∀ x ∈ s, k x ≠ 0 → 0 < f x / k x)
    (hzero : ∀ x ∈ s, k x = 0 → f x = 0 ∧ 0 < deriv f x / deriv k x) :
    ∃ ρ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ s ∧ (∀ x ∈ s, 0 < ρ x) ∧ ∀ x ∈ s, ρ x * k x = f x := by
  set ρ : ℝ → ℝ := fun x => if k x = 0 then deriv f x / deriv k x else f x / k x
  refine ⟨ρ, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : k x = 0
    · obtain ⟨hf0, hd⟩ := hzero x hx h
      obtain ⟨F, hF, hFx, hfF⟩ := exists_eventuallyEq_sub_mul hs hf hx hf0
      obtain ⟨K, hK, hKx, hkK⟩ := exists_eventuallyEq_sub_mul hs hk hx h
      have hne : K x ≠ 0 := hKx ▸ fun e => by simp [e] at hd
      refine (hF.contDiffAt.div hK.contDiffAt hne).congr_of_eventuallyEq ?_
      filter_upwards [hfF, hkK, hK.continuous.continuousAt.eventually_ne hne] with y hy1 hy2 hy3
      by_cases hy : k y = 0
      · obtain rfl : y = x := sub_eq_zero.1 ((mul_eq_zero.1 (hy2.symm.trans hy)).resolve_right hy3)
        simp [ρ, h, hFx, hKx]
      · simp only [ρ, if_neg hy, Pi.div_apply]
        rw [hy1, hy2, mul_div_mul_left]
        intro e
        exact hy (by rw [hy2, e, zero_mul])
    · refine (((hf.contDiffAt (hs.mem_nhds hx)).div (hk.contDiffAt (hs.mem_nhds hx)) h)
        ).congr_of_eventuallyEq ?_
      filter_upwards [((hk.contDiffAt (hs.mem_nhds hx)).continuousAt).eventually_ne h] with y hy
      simp [ρ, hy]
  · by_cases h : k x = 0
    · simp only [ρ, if_pos h]; exact (hzero x hx h).2
    · simp only [ρ, if_neg h]; exact hsign x hx h
  · by_cases h : k x = 0
    · rw [h, mul_zero, (hzero x hx h).1]
    · simp only [ρ, if_neg h, div_mul_cancel₀ _ h]

end Canon
