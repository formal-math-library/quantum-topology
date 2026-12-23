import Canon.Lemmas.QuantumSl2.UhRibbon.Scalar

/-!
# Quantum integers as scalars of representations of `U_h(sl₂)`

The balanced quantum integer `[k]` at `v = exp (h / 2)` is the scalar `QuantumSl2.UhRibbon`
writes as `quantumScalar k`, the value of `(K - K⁻¹) / (v - v⁻¹)` at weight `k`.
-/

noncomputable section

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon

namespace ComparisonTheorems.RepresentationRing

/-- `quantumScalar k` is the quantum integer `[k]` at `v = exp (h / 2)`, for `k ≥ 0`. -/
theorem quantumScalar_natCast (k : ℕ) : quantumScalar k = balancedInt vUnit k := by
  rcases k with _ | k
  · simp [quantumScalar_zero, balancedInt]
  refine mul_left_cancel₀ vDiff_ne_zero ?_
  rw [vDiff_mul_quantumScalar, Nat.cast_add_one k (R := ℤ), vDiff_mul_balancedInt]
  congr 1
  · show _ = rescale (1 / 2 : ℚ) (exp ℚ) ^ (k + 1)
    rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]
    congr 2
    push_cast
    ring
  · show _ = rescale (-1 / 2 : ℚ) (exp ℚ) ^ (k + 1)
    rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]
    congr 2
    push_cast
    ring

end ComparisonTheorems.RepresentationRing

end
