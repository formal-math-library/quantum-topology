import Canon.Lemmas.VonNeumann.Trace

/-!
# Strict positivity of a trace

For a trace `τ` of a von Neumann algebra `M` in the sense of `VonNeumannAlgebra.IsTrace`, the
value `τ (star x * x)` is a positive real number for every nonzero `x` in `M`: positivity and
faithfulness in one statement.
-/

open scoped ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The value of a trace at `star x * x` is a positive real number for `x ≠ 0` in `M`. -/
theorem IsTrace.exists_pos_eq_star_mul_self (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h0 : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ τ (star x * x) = r := by
  have hnn := hτ.star_mul_self_nonneg hx
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hnn
  have hne : τ (star x * x) ≠ 0 := fun h => h0 (hτ.eq_zero_of_star_mul_self hx h)
  refine ⟨(τ (star x * x)).re, lt_of_le_of_ne hre fun h => hne ?_, ?_⟩
  · exact Complex.ext h.symm (by simpa using him.symm)
  · exact Complex.ext (by simp) (by simpa using him.symm)

end VonNeumannAlgebra
