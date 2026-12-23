import Canon.Algebra.Central.PositiveInvolution
import Canon.Algebra.Central.PositiveInvolution.Sanity

namespace NT.Witnesses.Algebra.Central.PositiveInvolution

open PositiveInvolutionSanity

/-- The standard form `(u, v) ↦ Re (ū v)` on the `ℂ`-module `ℂ`, as an `ℝ`-bilinear form, is
hermitian over `(ℂ, conj)`: it is symmetric (`Re (v̄ u) = Re (conj (ū v))`) and balanced
(`Re (conj (b̄ u) v) = Re (ū (b v))`). -/
theorem stdForm_isBalancedHermitian : stdForm.IsBalancedHermitian ℂ := by
  refine ⟨⟨fun u v => ?_⟩, fun b u v => ?_⟩
  · rw [stdForm_apply, stdForm_apply, ← Complex.conj_re, ← Complex.star_def, star_mul, star_star]
  · simp only [stdForm_apply, smul_eq_mul, star_mul, star_star, mul_assoc]

end NT.Witnesses.Algebra.Central.PositiveInvolution

