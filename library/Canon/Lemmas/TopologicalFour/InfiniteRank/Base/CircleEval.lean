/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Laurent polynomials on the circle

The mean over the circle of the values of a Laurent polynomial is its constant coefficient: this
is how traces over the group ring of the infinite cyclic group become integrals.
-/

noncomputable section

namespace TopologicalFour.InfiniteRank

/-- The value of a Laurent polynomial at `exp (i θ)`. -/
def circleEval (θ : ℝ) : MonoidAlgebra ℂ (Multiplicative ℤ) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative ℤ)
    { toFun := fun k => Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I)
      map_one' := by simp
      map_mul' := fun a b => by rw [← Complex.exp_add]; push_cast [toAdd_mul]; ring_nf }

/-- The value of a monomial. -/
theorem circleEval_single (θ : ℝ) (k : Multiplicative ℤ) (c : ℂ) :
    circleEval θ (MonoidAlgebra.single k c) =
      c * Complex.exp ((Multiplicative.toAdd k : ℤ) * θ * Complex.I) := by
  simp [circleEval]

/-- The values depend continuously on the angle. -/
theorem continuous_circleEval (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    Continuous fun θ => circleEval θ r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simpa using continuous_const
  | add f g hf hg => simpa using hf.fun_add hg
  | single k c => simp only [circleEval_single]; fun_prop

/-- The mean value on the circle is the constant coefficient. -/
theorem integral_circleEval (r : MonoidAlgebra ℂ (Multiplicative ℤ)) :
    ∫ θ in -Real.pi..Real.pi, circleEval θ r = 2 * Real.pi * r.coeff 1 := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    rw [intervalIntegral.integral_add ((continuous_circleEval f).intervalIntegrable _ _)
      ((continuous_circleEval g).intervalIntegrable _ _), hf, hg]
    simp [mul_add]
  | single k c =>
    simp only [circleEval_single]
    rw [intervalIntegral.integral_const_mul]
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective k
    simp only [toAdd_ofAdd]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · have hne : Multiplicative.ofAdd m ≠ 1 := by simpa using hm
      have h : ((m : ℂ) * Complex.I) ≠ 0 := by simp [hm]
      simp only [mul_right_comm (m : ℂ) _ Complex.I]
      rw [integral_exp_mul_complex h]
      have he : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℝ)) =
          Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) :=
        Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by push_cast; ring⟩
      simp [he, hne.symm]

end TopologicalFour.InfiniteRank
