/-
The gauge group of the flat three-torus: inverses, products, and the action on configurations.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.SeibergWitten.Dirac
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Complex multiplication of spinors

* `SeibergWitten.direction_sq_add_sq_add_sq`: the direction of a vector field is a unit vector at
  every point where the field does not vanish: the squares of its three coordinates in the frame add
  up to one.
* `SeibergWitten.spinorSMul_spinorSMul`: complex multiplication of spinors is an action: for a unit
  vector `n`, multiplying by `z` and then by `w` is multiplying by `z * w`.
* `SeibergWitten.spinorSMul_inv_cancel`: complex multiplication of spinors is an action of the
  complex numbers of modulus one: for a unit vector `n`, multiplying by `z⁻¹` undoes multiplying by
  `z`.
-/

open Set Quaternion Manifold
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SeibergWitten

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of a vector field is a unit vector at every point where the field does not
vanish: the squares of its three coordinates in the frame add up to one. -/
theorem direction_sq_add_sq_add_sq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {x : M} (hu : u x ≠ 0) :
    direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1 := by
  set c : Fin 3 → ℝ := fun i => he.coeff i x (u x) with hc
  have hS : 0 < ∑ j, c j ^ 2 := by
    by_contra h
    have h0 : ∑ j, c j ^ 2 = 0 :=
      le_antisymm (not_lt.mp h) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hz : ∀ j, c j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (c j)).mp h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    apply hu
    rw [he.coeff_sum_eq u (mem_univ x)]
    simp [hc ▸ hz]
  have hr : Real.sqrt (∑ j, c j ^ 2) ^ 2 = ∑ j, c j ^ 2 := Real.sq_sqrt hS.le
  have h3 : ∑ j, c j ^ 2 = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := Fin.sum_univ_three _
  have hd : ∀ i, direction he u x i ^ 2 = (∑ j, c j ^ 2)⁻¹ * c i ^ 2 := fun i => by
    have h1 : direction he u x i = (Real.sqrt (∑ j, c j ^ 2))⁻¹ * c i := rfl
    rw [h1, mul_pow, inv_pow, hr]
  rw [hd 0, hd 1, hd 2, ← mul_add, ← mul_add, ← h3]
  exact inv_mul_cancel₀ hS.ne'

end Direction

/-- Complex multiplication of spinors is an action: for a unit vector `n`, multiplying by `z`
and then by `w` is multiplying by `z * w`. -/
theorem spinorSMul_spinorSMul {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (z w : ℂ)
    (ψ : ℍ[ℝ]) : spinorSMul n w (spinorSMul n z ψ) = spinorSMul n (z * w) ψ := by
  simp only [spinorSMul, Complex.mul_re, Complex.mul_im]
  ext
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-(ψ.re * z.im * w.im)) * hn
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-(ψ.imI * z.im * w.im)) * hn
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-(ψ.imJ * z.im * w.im)) * hn
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination (-(ψ.imK * z.im * w.im)) * hn

/-- Complex multiplication of spinors is an action of the complex numbers of modulus one: for
a unit vector `n`, multiplying by `z⁻¹` undoes multiplying by `z`. -/
theorem spinorSMul_inv_cancel {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (ψ : ℍ[ℝ]) : spinorSMul n z⁻¹ (spinorSMul n z ψ) = ψ := by
  have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
  rw [spinorSMul_spinorSMul hn, mul_inv_cancel₀ hz0]
  simp [spinorSMul]

end SeibergWitten
