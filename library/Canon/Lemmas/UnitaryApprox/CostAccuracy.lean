import Canon.Lemmas.UnitaryApprox.Frobenius

/-!
# The Frobenius norm of a matrix with small entries

The machine that approximates a unitary matrix by words measures the squared Frobenius distance
between the matrix of a word and a target through matrices of Gaussian rationals that
approximate the letters and the target entry by entry. The accuracy of this numeric cost rests
on the bound of this file: a square matrix whose entries have absolute value at most `δ` has
Frobenius norm at most the number of its rows times `δ`
(`UnitaryApprox.sqrt_sum_normSq_le_card_mul`).
-/

namespace UnitaryApprox

variable {ι : Type} [Fintype ι]

/-- A square matrix whose entries have absolute value at most `δ` has Frobenius norm at most the
number of its rows times `δ`. -/
theorem sqrt_sum_normSq_le_card_mul {X : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i k, ‖X i k‖ ≤ δ) :
    Real.sqrt (∑ i, ∑ k, Complex.normSq (X i k)) ≤ Fintype.card ι * δ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ∑ k, Complex.normSq (X i k) ≤ ∑ _i : ι, ∑ _k : ι, δ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (h i k) 2
    _ = (Fintype.card ι * δ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end UnitaryApprox
