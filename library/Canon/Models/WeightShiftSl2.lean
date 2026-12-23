import Canon.Models.FrobeniusCaseTwoSl2


noncomputable section

open scoped Matrix

namespace WeightShiftSl2

open QuantumGroup QuantumGroup.DrinfeldJimbo RootDatumSl2 DrinfeldJimboSl2 LusztigSl2
  FrobeniusQuotientSl2 FrobeniusCaseTwoSl2

def wt : Fin 2 → ℤ := ![1, -1]

def degreeMatrices (K : Type*) [Field K] (n : ℤ) : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | ∀ i j, M i j ≠ 0 → wt i - wt j = 2 * n}
  add_mem' := fun {M N} hM hN i j h => by
    by_cases hm : M i j = 0
    · rw [Matrix.add_apply, hm, zero_add] at h
      exact hN i j h
    · exact hM i j hm
  zero_mem' := fun i j h => absurd rfl h
  smul_mem' := fun c M hM i j h => hM i j (right_ne_zero_of_mul h)

theorem mul_mem_degreeMatrices {K : Type*} [Field K] {m n : ℤ} {M N : Matrix (Fin 2) (Fin 2) K}
    (hM : M ∈ degreeMatrices K m) (hN : N ∈ degreeMatrices K n) :
    M * N ∈ degreeMatrices K (m + n) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM i l (left_ne_zero_of_mul hl)
  have h2 := hN l j (right_ne_zero_of_mul hl)
  omega

theorem mem_weightSpace_iff {μ : ℤ} {m : Fin 2 → ℚ} :
    m ∈ weightSpace μ ↔ ∀ j, m j ≠ 0 → μ = wt j := by
  constructor
  · intro hm j hj
    fin_cases j
    · by_contra h
      exact hj (hm.1 h)
    · by_contra h
      exact hj (hm.2 h)
  · intro h
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h0
      exact h1 (h 0 h0)
    · by_contra h0
      exact h1 (h 1 h0)

theorem mulVec_mem_weightSpace {n μ : ℤ} {M : Matrix (Fin 2) (Fin 2) ℚ}
    (hM : M ∈ degreeMatrices ℚ n) {m : Fin 2 → ℚ} (hm : m ∈ weightSpace μ) :
    M *ᵥ m ∈ weightSpace (μ + 2 * n) := by
  rw [mem_weightSpace_iff] at hm ⊢
  intro i hi
  simp only [Matrix.mulVec, dotProduct] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have h1 := hM i j (left_ne_zero_of_mul hj)
  have h2 := hm j (right_ne_zero_of_mul hj)
  omega

end WeightShiftSl2
