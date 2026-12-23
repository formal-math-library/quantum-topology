/-
Algebra maps out of the reduced double of the quantum Borel algebra of `sl₂`: two characters, the
parity automorphism and the two-dimensional representation.
-/
import Canon.Lemmas.QuantumGroup.SlTwoDouble.Presentation
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Representations of `D_qB` and of `Ũ_q sl₂`

In the namespace `QuantumGroup.SlTwoDouble.quantumSlTwo`:

* `signCharacter`: the character of `D_qB` with `K^{±1/2} ↦ 1`, `L^{±1/2} ↦ -1`, `E, F ↦ 0`; it
  sends `H_∂` to `-1`, so `H_∂ ≠ 1` in `D_qB` when `2 ≠ 0`.
* `Reduced.counit`: the character of `Ũ_q sl₂` with `K^{±1/2} ↦ 1`, `E, F ↦ 0`.
* `Reduced.parity`: the automorphism of `Ũ_q sl₂` that fixes `E`, `F` and changes the sign of
  `K^{±1/2}`; it fixes `U_q sl₂` pointwise, so `K^{1/2}` is not in `U_q sl₂` when `2 ≠ 0`.
* `Reduced.fundamentalRep`: the two-dimensional representation of `Ũ_q sl₂`, `q = A²`, with
  `K^{1/2} ↦ diag(A, A⁻¹)`.
-/

universe u

namespace QuantumGroup

namespace SlTwoDouble

namespace quantumSlTwo

variable {R : Type u} [CommRing R] (q : Rˣ) [Invertible ((q : R) - ((q⁻¹ : Rˣ) : R))]

/-- The character of `D_qB` that sends `K^{1/2}` and `K^{-1/2}` to `1`, `L^{1/2}` and `L^{-1/2}`
to `-1`, and `E` and `F` to `0`. -/
noncomputable def signCharacter : Double q →ₐ[R] R :=
  lift q 1 1 (-1) (-1) 0 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

/-- The sign character sends `H_∂` to `-1`. -/
theorem signCharacter_boundary : signCharacter q (boundary q) = -1 := by
  rw [boundary, map_mul, signCharacter, lift_KhalfInv, lift_LhalfInv, one_mul]

/-- `H_∂ ≠ 1` in `D_qB` over a ring in which `2 ≠ 0`. -/
theorem boundary_ne_one (h2 : (2 : R) ≠ 0) : boundary q ≠ 1 := by
  intro h
  have h' := congrArg (signCharacter q) h
  rw [signCharacter_boundary, map_one] at h'
  exact h2 (by linear_combination -h')

namespace Reduced

/-- The character of `Ũ_q sl₂` that sends `K^{1/2}` and `K^{-1/2}` to `1`, and `E` and `F` to
`0`. -/
noncomputable def counit : Reduced q →ₐ[R] R :=
  lift q 0 0 1 1 (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The algebra endomorphism of `Ũ_q sl₂` that fixes `E` and `F` and sends `K^{1/2}`,
`K^{-1/2}` to their negatives. -/
noncomputable def parity : Reduced q →ₐ[R] Reduced q :=
  lift q (E q) (F q) (-Khalf q) (-KhalfInv q)
    (by rw [neg_mul_neg, Khalf_mul_KhalfInv]) (by rw [neg_mul_neg, KhalfInv_mul_Khalf])
    (by rw [mul_neg, neg_mul, smul_neg, E_mul_Khalf])
    (by rw [mul_neg, neg_mul, smul_neg, F_mul_Khalf])
    (by rw [neg_sq, neg_sq, E_mul_F_sub_F_mul_E])

/-- The parity endomorphism fixes `K = (K^{1/2})²`. -/
theorem parity_K : parity q (Khalf q ^ 2) = Khalf q ^ 2 := by
  rw [map_pow, parity, lift_Khalf, neg_sq]

/-- The parity endomorphism fixes `K⁻¹ = (K^{-1/2})²`. -/
theorem parity_Kinv : parity q (KhalfInv q ^ 2) = KhalfInv q ^ 2 := by
  rw [map_pow, parity, lift_KhalfInv, neg_sq]

end Reduced

/-- The parity endomorphism of `Ũ_q sl₂` fixes every element of `U_q sl₂`. -/
theorem parity_apply_of_mem (A : Rˣ) [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))]
    {x : Reduced (A ^ 2)} (hx : x ∈ quantumSlTwo A) :
    Reduced.parity (A ^ 2) x = x := by
  have h : quantumSlTwo A ≤ AlgHom.equalizer (Reduced.parity (A ^ 2)) (AlgHom.id R _) := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | rfl | rfl | rfl)
    · simp [Reduced.parity]
    · simp [Reduced.parity]
    · simpa [AlgHom.mem_equalizer] using Reduced.parity_K (A ^ 2)
    · simpa [AlgHom.mem_equalizer] using Reduced.parity_Kinv (A ^ 2)
  simpa [AlgHom.mem_equalizer] using h hx

/-- Over a ring in which `2 ≠ 0`, the element `K^{1/2}` of `Ũ_q sl₂` is not in `U_q sl₂`. -/
theorem Khalf_notMem_quantumSlTwo (A : Rˣ)
    [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))] (h2 : (2 : R) ≠ 0) :
    Reduced.Khalf (A ^ 2) ∉ quantumSlTwo A := by
  intro hmem
  have h := parity_apply_of_mem A hmem
  rw [Reduced.parity, Reduced.lift_Khalf] at h
  have h' : (2 : Reduced (A ^ 2)) = 0 := by
    have h1 : (-Reduced.Khalf (A ^ 2)) * Reduced.KhalfInv (A ^ 2) =
        Reduced.Khalf (A ^ 2) * Reduced.KhalfInv (A ^ 2) := by rw [h]
    rw [neg_mul, Reduced.Khalf_mul_KhalfInv] at h1
    have h3 := neg_add_cancel (1 : Reduced (A ^ 2))
    rwa [h1, one_add_one_eq_two] at h3
  have h'' := congrArg (Reduced.counit (A ^ 2)) h'
  rw [map_ofNat, map_zero] at h''
  exact h2 h''

namespace Reduced

/-- The two-dimensional representation of `Ũ_q sl₂` for `q = A²`: `E` and `F` act by the
elementary matrices `e₁₂` and `e₂₁`, and `K^{1/2}` by `diag(A, A⁻¹)`. -/
noncomputable def fundamentalRep (A : Rˣ)
    [Invertible (((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R))] :
    Reduced (A ^ 2) →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift (A ^ 2) !![0, 1; 0, 0] !![0, 0; 1, 0] !![(A : R), 0; 0, ((A⁻¹ : Rˣ) : R)]
    !![((A⁻¹ : Rˣ) : R), 0; 0, (A : R)]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by
      have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
      linear_combination (-((A⁻¹ : Rˣ) : R)) * hA)
    (by
      have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
      linear_combination (-(A : R)) * hA)
    (by
      have hu : ⅟(((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) *
          ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) = 1 := by
        have h' : (A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 =
            ((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R) := by simp
        rw [h']
        exact invOf_mul_self _
      generalize ⅟(((A ^ 2 : Rˣ) : R) - (((A ^ 2)⁻¹ : Rˣ) : R)) = c at hu ⊢
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, pow_two]
      · linear_combination -hu
      · linear_combination hu)

end Reduced

end quantumSlTwo

end SlTwoDouble

end QuantumGroup
