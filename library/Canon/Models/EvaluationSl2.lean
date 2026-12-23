import Canon.Models.FrobeniusQuotientSl2


noncomputable section

open scoped Matrix TensorProduct

namespace EvaluationSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2

variable {K : Type} [Field K] [Algebra ℚ K]

def regularAtK (a : K) : Subring (RatFunc ℚ) where
  carrier := {f | Polynomial.eval₂ (algebraMap ℚ K) a (RatFunc.denom f) ≠ 0}
  one_mem' := by
    show Polynomial.eval₂ (algebraMap ℚ K) a (RatFunc.denom 1) ≠ 0
    rw [RatFunc.denom_one, Polynomial.eval₂_one]
    exact one_ne_zero
  zero_mem' := by
    show Polynomial.eval₂ (algebraMap ℚ K) a (RatFunc.denom 0) ≠ 0
    rw [RatFunc.denom_zero, Polynomial.eval₂_one]
    exact one_ne_zero
  neg_mem' {x} hx h := by
    have hx' : -x = RatFunc.C (-1 : ℚ) * x := by rw [map_neg, map_one, neg_one_mul]
    rw [hx'] at h
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_mul_dvd _ x) h
    rw [Polynomial.eval₂_mul, RatFunc.denom_C, Polynomial.eval₂_one, one_mul] at this
    exact hx this
  mul_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_mul_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this
  add_mem' {x y} hx hy h := by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (RatFunc.denom_add_dvd x y) h
    rw [Polynomial.eval₂_mul] at this
    exact mul_ne_zero hx hy this

theorem X_mem_regularAtK (a : K) : (RatFunc.X : RatFunc ℚ) ∈ regularAtK a := by
  show Polynomial.eval₂ (algebraMap ℚ K) a (RatFunc.denom RatFunc.X) ≠ 0
  rw [RatFunc.denom_X, Polynomial.eval₂_one]
  exact one_ne_zero

theorem X_inv_mem_regularAtK {a : K} (ha : a ≠ 0) :
    (RatFunc.X : RatFunc ℚ)⁻¹ ∈ regularAtK a := by
  show Polynomial.eval₂ (algebraMap ℚ K) a (RatFunc.denom RatFunc.X⁻¹) ≠ 0
  have hd := RatFunc.denom_div_dvd (K := ℚ) 1 Polynomial.X
  rw [map_one, RatFunc.algebraMap_X, one_div] at hd
  intro h0
  have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd h0
  rw [Polynomial.eval₂_X] at this
  exact ha this

theorem regular_mul {a : K} {M N : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
    (hM : ∀ i j, M i j ∈ regularAtK a) (hN : ∀ i j, N i j ∈ regularAtK a) :
    ∀ i j, (M * N) i j ∈ regularAtK a := fun i j => by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hM _ _) (hN _ _)) (mul_mem (hM _ _) (hN _ _))

theorem conjMat_regularK {a : K} (ha : a ≠ 0) :
    (∀ i j, conjMat i j ∈ regularAtK a) ∧ ∀ i j, conjMatInv i j ∈ regularAtK a := by
  have h1 := X_mem_regularAtK a
  have h2 := X_inv_mem_regularAtK ha
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [conjMat, conjMatInv, h1, h2, zero_mem, one_mem]

def regularSubringK (a : K) : Subring (DrinfeldJimbo ℚ gramSl2 gramSl2 1) where
  carrier := {x | ∀ i j, rep ℚ x i j ∈ regularAtK a}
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

end EvaluationSl2
