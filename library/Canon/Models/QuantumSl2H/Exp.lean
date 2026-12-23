import Canon.Models.QuantumSl2H.Header
import Mathlib.RingTheory.PowerSeries.Exp

noncomputable section

open PowerSeries

namespace UhSl2

/-- `H ∈ U(sl₂)`. -/
abbrev hU : U := UniversalEnvelopingAlgebra.ι ℚ hL

/-- The substitution `h ↦ h H`: `Σₙ pₙ hⁿ ↦ Σₙ pₙ hⁿ Hⁿ`. -/
def evalH (p : ℚ⟦X⟧) : UU := mk fun n => coeff n p • hU ^ n

theorem evalH_mul (p q : ℚ⟦X⟧) : evalH (p * q) = evalH p * evalH q := by
  ext n
  simp only [evalH, coeff_mk, coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [smul_mul_smul_comm, ← pow_add, hx]

theorem evalH_one : evalH 1 = 1 := by
  ext n
  rcases n with _ | n <;> simp [evalH, coeff_one]

theorem expH_eq (s : ℚ) : expH s = evalH (rescale s (exp ℚ)) := by
  ext n
  simp [expH, evalH, coeff_rescale, coeff_exp, div_eq_mul_inv]

/-- `exp(s h H) exp(t h H) = exp((s + t) h H)`. -/
theorem expH_mul_expH (s t : ℚ) : expH s * expH t = expH (s + t) := by
  rw [expH_eq, expH_eq, expH_eq, ← evalH_mul, exp_mul_exp_eq_exp_add]

/-- `exp(0) = 1`. -/
theorem expH_zero : expH 0 = 1 := by
  rw [expH_eq, ← evalH_one]
  congr 1
  ext n
  rcases n with _ | n <;> simp [coeff_one]

/-- `K⁻¹ = exp(-h H/8)` as a unit, with inverse `K`. -/
def balancedUnit : UUˣ where
  val := Kinv
  inv := K
  val_inv := by rw [expH_mul_expH]; norm_num [expH_zero]
  inv_val := by rw [expH_mul_expH]; norm_num [expH_zero]

end UhSl2
