/-
Values of the theta function of the square lattice at half periods.
-/
import Canon.Geometry.Manifold.RiemannSurface.ThetaFunction
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The theta function of `τ = i` at half periods

`θ(0)` and `θ(1/2)` are not zero, `θ((1 + i)/2)` is zero, and a shift by a period multiplies by
an exponential.
-/

noncomputable section

open scoped Real

namespace TopologicalRecursion.SquareLatticeTheta

open Complex

/-- With zero `μ` the function is Jacobi's at the sum of the argument and `ν`. -/
theorem eq_jacobiTheta₂ (ν w : Fin 1 → ℂ) :
    RiemannSurface.thetaWithCharacteristic !![I] 0 ν w = jacobiTheta₂ (w 0 + ν 0) I := by
  rw [RiemannSurface.thetaWithCharacteristic, jacobiTheta₂,
    ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  simp [RiemannSurface.thetaTerm, jacobiTheta₂_term, dotProduct, Matrix.mulVec]
  ring_nf

theorem norm_jacobiTheta_sub_one_lt {τ : ℂ} (hτ : 1 ≤ τ.im) : ‖jacobiTheta τ - 1‖ < 1 := by
  refine (norm_jacobiTheta_sub_one_le (zero_lt_one.trans_le hτ)).trans_lt ?_
  have h3 := Real.pi_gt_three
  have h2 : Real.exp (-π * τ.im) ≤ 1 / 4 := by
    have : π ≤ π * τ.im := le_mul_of_one_le_right Real.pi_pos.le hτ
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by linarith) (Real.add_one_le_exp _))
  calc 2 / (1 - Real.exp (-π * τ.im)) * Real.exp (-π * τ.im)
      ≤ 2 / (3 / 4) * (1 / 4) := by gcongr; linarith
    _ < 1 := by norm_num

theorem jacobiTheta₂_zero_ne_zero : jacobiTheta₂ 0 I ≠ 0 := by
  rw [← jacobiTheta_eq_jacobiTheta₂]
  intro h
  have := norm_jacobiTheta_sub_one_lt (τ := I) (by simp)
  simp [h] at this

theorem jacobiTheta₂_half_ne_zero : jacobiTheta₂ (1 / 2) I ≠ 0 := by
  have e : jacobiTheta₂ (1 / 2) I = jacobiTheta (I + 1) := by
    rw [jacobiTheta₂, jacobiTheta]
    refine tsum_congr fun n => ?_
    rw [jacobiTheta₂_term, Complex.exp_eq_exp_iff_exists_int]
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n - 1)
    refine ⟨-k, ?_⟩
    have hk' : ((n : ℂ) - 1) * ((n : ℂ) - 1 + 1) = (k : ℂ) + k := by exact_mod_cast hk
    push_cast
    linear_combination (-(π : ℂ) * I) * hk'
  rw [e]
  intro h
  have := norm_jacobiTheta_sub_one_lt (τ := I + 1) (by simp)
  simp [h] at this

/-- At `(1 + i)/2` the function vanishes. -/
theorem jacobiTheta₂_half_periods : jacobiTheta₂ (1 / 2 + I / 2) I = 0 := by
  have h1 : jacobiTheta₂ (1 / 2 - I / 2) I = jacobiTheta₂ (1 / 2 + I / 2) I := by
    rw [← jacobiTheta₂_neg_left, show -(1 / 2 - I / 2) = -(1 / 2 : ℂ) + I / 2 by ring,
      ← jacobiTheta₂_add_left, show -(1 / 2 : ℂ) + I / 2 + 1 = 1 / 2 + I / 2 by ring]
  have h2 := jacobiTheta₂_add_left' (1 / 2 - I / 2) I
  rw [show 1 / 2 - I / 2 + I = (1 / 2 + I / 2 : ℂ) by ring,
    show -(π : ℂ) * I * (I + 2 * (1 / 2 - I / 2)) = -((π : ℂ) * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I, h1] at h2
  linear_combination (1 / 2 : ℂ) * h2

end TopologicalRecursion.SquareLatticeTheta

end
