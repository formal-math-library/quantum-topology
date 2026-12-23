/-
Balanced products of four linear factors.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Balanced products of four linear factors

The products of `(x + h + n)(x + k + n) / ((x + n)(x + h + k + n))` over `n < N` tend to
`Γ(x) Γ(x + h + k) / (Γ(x + h) Γ(x + k))`.
-/

open Filter Topology Finset

namespace Complex

/-- The limit of a balanced product of four linear factors. -/
theorem tendsto_prod_gamma_ratio {x h k : ℂ}
    (hh : ∀ m : ℕ, x + h ≠ -m) (hk : ∀ m : ℕ, x + k ≠ -m) :
    Tendsto (fun N : ℕ => ∏ n ∈ range N,
      (x + h + n) * (x + k + n) / ((x + n) * (x + h + k + n))) atTop
      (𝓝 (Gamma x * Gamma (x + h + k) / (Gamma (x + h) * Gamma (x + k)))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine Tendsto.congr' ?_ (((GammaSeq_tendsto_Gamma x).mul (GammaSeq_tendsto_Gamma (x + h + k))).div
    ((GammaSeq_tendsto_Gamma (x + h)).mul (GammaSeq_tendsto_Gamma (x + k)))
    (mul_ne_zero (Gamma_ne_zero hh) (Gamma_ne_zero hk)))
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hf : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  simp only [Pi.div_apply, GammaSeq, prod_div_distrib, prod_mul_distrib, cpow_add _ _ hN']
  have hx : (N : ℂ) ^ x ≠ 0 := by simp [cpow_eq_zero_iff, hN']
  have hh' : (N : ℂ) ^ h ≠ 0 := by simp [cpow_eq_zero_iff, hN']
  have hk' : (N : ℂ) ^ k ≠ 0 := by simp [cpow_eq_zero_iff, hN']
  field_simp

end Complex
