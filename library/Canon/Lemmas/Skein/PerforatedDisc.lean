import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A disc with two holes is connected

The closed disc of radius `R` with the open discs of radius `r` around `±2` removed is connected
when `2 + r ≤ R`: every point is joined to the outer circle by a vertical segment.

* `Complex.isConnected_perforatedDisc`
-/

open Set Metric

namespace Complex

/-- The closed disc of radius `R` without the open discs of radius `r` around `±2` is connected. -/
theorem isConnected_perforatedDisc {R r : ℝ} (hr : 0 ≤ r) (hR : 2 + r ≤ R) :
    IsConnected {x : ℂ | ‖x‖ ≤ R ∧ r ≤ ‖x - -2‖ ∧ r ≤ ‖x - 2‖} := by
  have hcirc : sphere (0 : ℂ) R ⊆ {x : ℂ | ‖x‖ ≤ R ∧ r ≤ ‖x - -2‖ ∧ r ≤ ‖x - 2‖} := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hx
    refine ⟨hx.le, ?_, ?_⟩
    · have := norm_sub_norm_le x (-2)
      rw [hx, norm_neg] at this; norm_num at this ⊢; linarith
    · have := norm_sub_norm_le x 2
      rw [hx] at this; norm_num at this; linarith
  have hS : IsConnected (sphere (0 : ℂ) R) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      0 (by linarith)
  obtain ⟨a, ha⟩ := hS.nonempty
  refine ⟨⟨a, hcirc ha⟩, isPreconnected_of_forall a fun z hz ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hz
  have hre : z.re ^ 2 ≤ R ^ 2 := by
    have := abs_re_le_norm z
    nlinarith [sq_abs z.re, abs_nonneg z.re]
  set v := if 0 ≤ z.im then √(R ^ 2 - z.re ^ 2) else -√(R ^ 2 - z.re ^ 2) with hv
  have hv2 : v ^ 2 = R ^ 2 - z.re ^ 2 := by
    rw [hv]; split_ifs <;> simp [Real.sq_sqrt (sub_nonneg.2 hre)]
  have hsq : ∀ x : ℂ, ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := fun x ↦ by
    rw [Complex.sq_norm, normSq_apply]; ring
  have him : z.im ^ 2 ≤ v ^ 2 := by
    have := hsq z; nlinarith [norm_nonneg z]
  have hsign : 0 ≤ z.im * v := by
    rw [hv]; split_ifs with h
    · exact mul_nonneg h (Real.sqrt_nonneg _)
    · nlinarith [Real.sqrt_nonneg (R ^ 2 - z.re ^ 2)]
  let w : ℂ := ⟨z.re, v⟩
  have hw : w ∈ sphere (0 : ℂ) R := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by linarith), hsq]
    show z.re ^ 2 + v ^ 2 = R ^ 2
    linarith
  refine ⟨segment ℝ z w ∪ sphere 0 R, union_subset ?_ hcirc, Or.inr ha,
    Or.inl (left_mem_segment ℝ _ _),
    (convex_segment z w).isPreconnected.union w (right_mem_segment ℝ _ _) hw hS.isPreconnected⟩
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have e1 : (s • z + t • w).re = z.re := by
    simp [w]; rw [← add_mul, hst, one_mul]
  have e2 : (s • z + t • w).im = s * z.im + t * v := by simp [w]
  have hab : z.im ^ 2 ≤ z.im * v := by
    calc z.im ^ 2 = |z.im| * |z.im| := by rw [abs_mul_abs_self]; ring
      _ ≤ |z.im| * |v| := mul_le_mul_of_nonneg_left (sq_le_sq.1 him) (abs_nonneg _)
      _ = z.im * v := by rw [← abs_mul, abs_of_nonneg hsign]
  have hlo : z.im ^ 2 ≤ (s * z.im + t * v) ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg hs ht),
      mul_le_mul_of_nonneg_left him (sq_nonneg (1 - s))]
  have hhi : (s * z.im + t * v) ^ 2 ≤ v ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (z.im - v)),
      mul_le_mul_of_nonneg_left him hs]
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), hsq, e1, e2]
    linarith
  · refine h2.trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq, sub_re, sub_im, sub_re, sub_im, e1,
      e2]
    simpa using hlo
  · refine h3.trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, hsq, sub_re, sub_im, sub_re, sub_im, e1,
      e2]
    simpa using hlo

end Complex
