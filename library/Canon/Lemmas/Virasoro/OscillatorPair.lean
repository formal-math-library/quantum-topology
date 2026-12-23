import Canon.Lemmas.Virasoro.OscillatorField
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The two stress–energy fields of the free boson with both chiralities

On the tensor product of two Fock spaces the oscillator operators of the first factor and those
of the second factor are the coefficients of two fields, each with the Virasoro relations of
central charge `1`, and the coefficients of the one commute with those of the other.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace Virasoro.Oscillator

/-- The operators `L μ n ⊗ 1` kill a given vector for large `n`. -/
theorem exists_forall_lt_rTensor_L_apply_eq_zero (μ : ℂ) (t : Fock ⊗[ℂ] Fock) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → (L μ n).rTensor Fock t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun n _ => map_zero _⟩
  | tmul p r =>
    obtain ⟨N, hN⟩ := exists_forall_lt_L_apply_eq_zero μ p
    exact ⟨N, fun n hn => by rw [LinearMap.rTensor_tmul, hN n hn, zero_tmul]⟩
  | add t u ht hu =>
    obtain ⟨N, hN⟩ := ht
    obtain ⟨N', hN'⟩ := hu
    refine ⟨max N N', fun n hn => ?_⟩
    rw [map_add, hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hN' n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]

/-- The operators `1 ⊗ L μ n` kill a given vector for large `n`. -/
theorem exists_forall_lt_lTensor_L_apply_eq_zero (μ : ℂ) (t : Fock ⊗[ℂ] Fock) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → (L μ n).lTensor Fock t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, fun n _ => map_zero _⟩
  | tmul p r =>
    obtain ⟨N, hN⟩ := exists_forall_lt_L_apply_eq_zero μ r
    exact ⟨N, fun n hn => by rw [LinearMap.lTensor_tmul, hN n hn, tmul_zero]⟩
  | add t u ht hu =>
    obtain ⟨N, hN⟩ := ht
    obtain ⟨N', hN'⟩ := hu
    refine ⟨max N N', fun n hn => ?_⟩
    rw [map_add, hN n (lt_of_le_of_lt (le_max_left _ _) hn),
      hN' n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]

/-- The field `T(z) ⊗ 1 = ∑ (L μ n ⊗ 1) z^{-n-2}` on the tensor product of two Fock spaces. -/
def fieldLeft (μ : ℂ) : VertexOperator ℂ (Fock ⊗[ℂ] Fock) :=
  VertexOperator.of_coeff (fun k : ℤ => (L μ (-k - 2)).rTensor Fock) fun t => by
    obtain ⟨N, hN⟩ := exists_forall_lt_rTensor_L_apply_eq_zero μ t
    refine ⟨-N - 2, fun k hk => ?_⟩
    by_contra hlt
    exact hk (hN (-k - 2) (by omega))

/-- The field `1 ⊗ T(z) = ∑ (1 ⊗ L μ n) z^{-n-2}` on the tensor product of two Fock spaces. -/
def fieldRight (μ : ℂ) : VertexOperator ℂ (Fock ⊗[ℂ] Fock) :=
  VertexOperator.of_coeff (fun k : ℤ => (L μ (-k - 2)).lTensor Fock) fun t => by
    obtain ⟨N, hN⟩ := exists_forall_lt_lTensor_L_apply_eq_zero μ t
    refine ⟨-N - 2, fun k hk => ?_⟩
    by_contra hlt
    exact hk (hN (-k - 2) (by omega))

/-- The coefficient of index `n + 1` of the field `fieldLeft μ` is the operator `L μ n` acting on
the first factor. -/
theorem ncoeff_fieldLeft (μ : ℂ) (n : ℤ) :
    VertexOperator.ncoeff (fieldLeft μ) (n + 1) = (L μ n).rTensor Fock := by
  rw [fieldLeft, VertexOperator.ncoeff_of_coeff]
  congr 2
  ring

/-- The coefficient of index `n + 1` of the field `fieldRight μ` is the operator `L μ n` acting on
the second factor. -/
theorem ncoeff_fieldRight (μ : ℂ) (n : ℤ) :
    VertexOperator.ncoeff (fieldRight μ) (n + 1) = (L μ n).lTensor Fock := by
  rw [fieldRight, VertexOperator.ncoeff_of_coeff]
  congr 2
  ring

/-- The coefficients of `T(z) ⊗ 1` satisfy the Virasoro relations with central charge `1`. -/
theorem ncoeff_fieldLeft_mul_sub (μ : ℂ) (m n : ℤ) :
    VertexOperator.ncoeff (fieldLeft μ) (m + 1) * VertexOperator.ncoeff (fieldLeft μ) (n + 1) -
        VertexOperator.ncoeff (fieldLeft μ) (n + 1) * VertexOperator.ncoeff (fieldLeft μ) (m + 1) =
      ((m - n : ℤ) : ℂ) • VertexOperator.ncoeff (fieldLeft μ) (m + n + 1) +
        (if m + n = 0 then (1 : ℂ) / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) •
          (1 : Module.End ℂ (Fock ⊗[ℂ] Fock)) := by
  have h := congrArg (Module.End.rTensorAlgHom ℂ Fock Fock) (L_mul_sub μ m n)
  have e : ∀ f : Module.End ℂ Fock, Module.End.rTensorAlgHom ℂ Fock Fock f = f.rTensor Fock :=
    fun f => rfl
  simp only [map_sub, map_mul, map_add, map_smul, map_one] at h
  simp only [e] at h
  rw [ncoeff_fieldLeft, ncoeff_fieldLeft, ncoeff_fieldLeft, h]
  congr 2
  split_ifs <;> ring

/-- The coefficients of `1 ⊗ T(z)` satisfy the Virasoro relations with central charge `1`. -/
theorem ncoeff_fieldRight_mul_sub (μ : ℂ) (m n : ℤ) :
    VertexOperator.ncoeff (fieldRight μ) (m + 1) * VertexOperator.ncoeff (fieldRight μ) (n + 1) -
        VertexOperator.ncoeff (fieldRight μ) (n + 1) *
          VertexOperator.ncoeff (fieldRight μ) (m + 1) =
      ((m - n : ℤ) : ℂ) • VertexOperator.ncoeff (fieldRight μ) (m + n + 1) +
        (if m + n = 0 then (1 : ℂ) / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) •
          (1 : Module.End ℂ (Fock ⊗[ℂ] Fock)) := by
  have h := congrArg (Module.End.lTensorAlgHom ℂ Fock Fock) (L_mul_sub μ m n)
  have e : ∀ f : Module.End ℂ Fock, Module.End.lTensorAlgHom ℂ Fock Fock f = f.lTensor Fock :=
    fun f => rfl
  simp only [map_sub, map_mul, map_add, map_smul, map_one] at h
  simp only [e] at h
  rw [ncoeff_fieldRight, ncoeff_fieldRight, ncoeff_fieldRight, h]
  congr 2
  split_ifs <;> ring

/-- The coefficients of `T(z) ⊗ 1` commute with those of `1 ⊗ T(z)`. -/
theorem ncoeff_fieldLeft_mul_ncoeff_fieldRight (μ ν : ℂ) (m n : ℤ) :
    VertexOperator.ncoeff (fieldLeft μ) (m + 1) * VertexOperator.ncoeff (fieldRight ν) (n + 1) =
      VertexOperator.ncoeff (fieldRight ν) (n + 1) * VertexOperator.ncoeff (fieldLeft μ) (m + 1) := by
  rw [ncoeff_fieldLeft, ncoeff_fieldRight, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

end Virasoro.Oscillator
