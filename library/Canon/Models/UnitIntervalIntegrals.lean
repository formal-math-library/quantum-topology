import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory

namespace UnitIntervalIntegrals

/-- The moments of Lebesgue measure on `(0, 1]`: `∫_{(0,1]} tⁿ dt = 1 / (n + 1)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
-/
theorem integral_Ioc_pow (n : ℕ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, t ^ n = 1 / ((n : ℝ) + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

/-- `t ↦ t⁻¹` is not integrable on `(0, 1]`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
-/
theorem not_integrableOn_Ioc_inv : ¬ IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 0 1) := by
  intro h
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h
  rw [intervalIntegrable_inv_iff] at h2
  simp at h2

end UnitIntervalIntegrals
