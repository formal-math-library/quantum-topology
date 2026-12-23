import Canon.Models.DrinfeldJimboSl2
import Canon.Models.LusztigSl2
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.SmallQuantumGroup
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core


noncomputable section

open scoped Matrix TensorProduct

namespace FrobeniusQuotientSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2

theorem X_mem_regularAt (a : ℚ) : (RatFunc.X : RatFunc ℚ) ∈ regularAt ℚ a := by
  show Polynomial.eval₂ (RingHom.id ℚ) a (RatFunc.denom RatFunc.X) ≠ 0
  rw [RatFunc.denom_X, Polynomial.eval₂_one]
  exact one_ne_zero

theorem X_inv_mem_regularAt {a : ℚ} (ha : a ≠ 0) : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ regularAt ℚ a := by
  show Polynomial.eval₂ (RingHom.id ℚ) a (RatFunc.denom RatFunc.X⁻¹) ≠ 0
  have hd := RatFunc.denom_div_dvd (K := ℚ) 1 Polynomial.X
  rw [map_one, RatFunc.algebraMap_X, one_div] at hd
  intro h0
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd h0
  rw [Polynomial.eval₂_X] at this
  exact ha this

theorem vpow_one_neg_one : vpow ℚ 1 = RatFunc.X ∧ vpow ℚ (-1) = RatFunc.X⁻¹ := by
  refine ⟨?_, ?_⟩ <;>
  simp only [vpow, zpow_one, zpow_neg, Units.val_inv_eq_inv_val, ratParam, Units.val_mk0]

def conjMat : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) := !![0, 1; -RatFunc.X, 0]

def conjMatInv : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) := !![0, -RatFunc.X⁻¹; 1, 0]

theorem conjMat_mul_inv : conjMat * conjMatInv = 1 ∧ conjMatInv * conjMat = 1 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨?_, ?_⟩ <;>
  simp [conjMat, conjMatInv, Matrix.one_fin_two, hX]

def conjAlgHom :
    Matrix (Fin 2) (Fin 2) (RatFunc ℚ) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ) where
  toFun x := conjMat * x * conjMatInv
  map_one' := by rw [mul_one, conjMat_mul_inv.1]
  map_mul' x y := by
    simp only [mul_assoc]
    rw [← mul_assoc conjMatInv conjMat, conjMat_mul_inv.2, one_mul]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one,
      conjMat_mul_inv.1]

theorem regular_mul {a : ℚ} {M N : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
    (hM : ∀ i j, M i j ∈ regularAt ℚ a) (hN : ∀ i j, N i j ∈ regularAt ℚ a) :
    ∀ i j, (M * N) i j ∈ regularAt ℚ a := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hM _ _) (hN _ _)) (mul_mem (hM _ _) (hN _ _))

theorem conjMat_regular {a : ℚ} (ha : a ≠ 0) :
    (∀ i j, conjMat i j ∈ regularAt ℚ a) ∧ ∀ i j, conjMatInv i j ∈ regularAt ℚ a := by
  have h1 := X_mem_regularAt a
  have h2 := X_inv_mem_regularAt ha
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [conjMat, conjMatInv, h1, h2, zero_mem, one_mem]

def regularSubring (a : ℚ) : Subring (DrinfeldJimbo ℚ gramSl2 gramSl2 1) where
  carrier := {x | ∀ i j, rep ℚ x i j ∈ regularAt ℚ a}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢
    exact regular_mul hx hy
  one_mem' := by
    simp only [Set.mem_ofPred_eq, map_one]
    intro i j
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢
    exact fun i j => add_mem (hx i j) (hy i j)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact fun _ _ => zero_mem _
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_neg] at hx ⊢
    exact fun i j => neg_mem (hx i j)

end FrobeniusQuotientSl2
