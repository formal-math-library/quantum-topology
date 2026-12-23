/-
The product formula for the R-matrix on the natural module of quantum `sl₃`, along both words.
-/
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The R-matrix of the natural module of quantum `𝔰𝔩₃` along both reduced words

For the weight data `WeightData.nat3E`, `WeightData.nat3F`, `WeightData.nat3W` of the natural
module of quantum `sl₃` over a commutative ring, with any unit `v`:

* `braidElt_nat3_zero`, `braidElt_nat3_one` and their inverses: Lusztig's braid elements
  `x₀ ↦ -v x₁`, `x₁ ↦ x₀` and `x₁ ↦ -v x₂`, `x₂ ↦ x₁`;
* the root vectors of the non-simple root along the two reduced words of the longest element:
  `T₀(E₁) = E₀₂`, `T₀(F₁) = E₂₀` along `0, 1, 0` and `T₁(E₀) = -v⁻¹ E₀₂`, `T₁(F₀) = -v E₂₀`
  along `1, 0, 1`; their tensor products agree;
* `rMatrix_nat3_eq`: the product formula `QuantumGroup.rMatrixFormula` has the same value along both
  words, the diagonal factor times `1 + (v - v⁻¹) (E₀₁ ⊗ E₁₀ + E₀₂ ⊗ E₂₀ + E₁₂ ⊗ E₂₁)`.
-/

namespace QuantumGroup

namespace WeightData

open TensorProduct

variable (R : Type*) [CommRing R]

/-- The coordinate projections of the natural module of quantum `sl₃`. -/
theorem coordProj_nat3 (i : Fin 2) (n : ℤ) :
    coordProj (nat3W R) i n = ∑ μ ∈ nat3Weights with μ i = n, nat3W R μ := by
  rw [coordProj, finsum_mem_eq_sum_filter _ nat3Weights _ (fun μ h => nat3W_of_notMem R h)]

variable {R}

/-- On the natural module of quantum `sl₃` the braid element of an index is a finite sum. -/
theorem braidElt_nat3_eq_sum (v : Rˣ) (e f : ℕ → Matrix (Fin 3) (Fin 3) R)
    (P : ℤ → Matrix (Fin 3) (Fin 3) R) (he : ∀ n, 2 ≤ n → e n = 0) (hf : ∀ n, 2 ≤ n → f n = 0) :
    braidElt v e f P = ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, ∑ c ∈ Finset.range 2,
      braidTerm v e f P a b c := by
  rw [braidElt]
  refine finsum_nat3_eq_sum_range (fun x : ℕ × ℕ × ℕ => braidTerm v e f P x.1 x.2.1 x.2.2) 2 ?_
  rintro a b c (h | h | h)
  · simp [braidTerm, he a h]
  · simp [braidTerm, hf b h]
  · simp [braidTerm, he c h]

/-- The first braid element of the natural module of quantum `sl₃`: `x₀ ↦ -v x₁`, `x₁ ↦ x₀`,
`x₂ ↦ x₂`. -/
theorem braidElt_nat3_zero (v : Rˣ) :
    braidElt v (nat3E R 0) (nat3F R 0) (coordProj (nat3W R) 0) =
      Matrix.single 2 2 1 + Matrix.single 0 1 1 - (v : R) • Matrix.single 1 0 1 := by
  rw [braidElt_nat3_eq_sum v _ _ _ (fun n h => nat3E_of_two_le R 0 h)
    (fun n h => nat3F_of_two_le R 0 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The second braid element of the natural module of quantum `sl₃`: `x₀ ↦ x₀`, `x₁ ↦ -v x₂`,
`x₂ ↦ x₁`. -/
theorem braidElt_nat3_one (v : Rˣ) :
    braidElt v (nat3E R 1) (nat3F R 1) (coordProj (nat3W R) 1) =
      Matrix.single 0 0 1 + Matrix.single 1 2 1 - (v : R) • Matrix.single 2 1 1 := by
  rw [braidElt_nat3_eq_sum v _ _ _ (fun n h => nat3E_of_two_le R 1 h)
    (fun n h => nat3F_of_two_le R 1 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The inverse of the first braid element of the natural module of quantum `sl₃`. -/
theorem braidElt_inv_nat3_zero (v : Rˣ) :
    braidElt v⁻¹ (nat3F R 0) (nat3E R 0) (fun n => coordProj (nat3W R) 0 (-n)) =
      Matrix.single 2 2 1 + Matrix.single 1 0 1 - ((v⁻¹ : Rˣ) : R) • Matrix.single 0 1 1 := by
  rw [braidElt_nat3_eq_sum v⁻¹ _ _ _ (fun n h => nat3F_of_two_le R 0 h)
    (fun n h => nat3E_of_two_le R 0 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- The inverse of the second braid element of the natural module of quantum `sl₃`. -/
theorem braidElt_inv_nat3_one (v : Rˣ) :
    braidElt v⁻¹ (nat3F R 1) (nat3E R 1) (fun n => coordProj (nat3W R) 1 (-n)) =
      Matrix.single 0 0 1 + Matrix.single 2 1 1 - ((v⁻¹ : Rˣ) : R) • Matrix.single 1 2 1 := by
  rw [braidElt_nat3_eq_sum v⁻¹ _ _ _ (fun n h => nat3F_of_two_le R 1 h)
    (fun n h => nat3E_of_two_le R 1 h)]
  simp [Finset.sum_range_succ, braidTerm, nat3E, nat3F, coordProj_nat3, nat3Weights,
    Finset.sum_filter, nat3W, -Matrix.smul_single]
  abel

/-- Conjugation along a word on the natural module of quantum `sl₃`, through the explicit braid
elements. -/
theorem braidConj_nat3 (v : Rˣ) (w : List (Fin 2)) (x : Matrix (Fin 3) (Fin 3) R) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w x =
      w.foldr (fun i y =>
        (if i = 0 then Matrix.single 2 2 1 + Matrix.single 0 1 1 - (v : R) • Matrix.single 1 0 1
          else Matrix.single 0 0 1 + Matrix.single 1 2 1 - (v : R) • Matrix.single 2 1 1) * y *
        (if i = 0 then
          Matrix.single 2 2 1 + Matrix.single 1 0 1 - ((v⁻¹ : Rˣ) : R) • Matrix.single 0 1 1
          else
          Matrix.single 0 0 1 + Matrix.single 2 1 1 - ((v⁻¹ : Rˣ) : R) • Matrix.single 1 2 1)) x := by
  rw [braidConj]
  congr 1
  funext i y
  fin_cases i
  · simp [braidElt_nat3_zero, braidElt_inv_nat3_zero]
  · simp [braidElt_nat3_one, braidElt_inv_nat3_one]

/-- Conjugation along any word fixes the identity on the natural module of quantum `sl₃`: the
two elements of each index are inverse to each other. -/
theorem braidConj_nat3_one (v : Rˣ) (w : List (Fin 2)) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w 1 = 1 := by
  rw [braidConj_nat3]
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.foldr_cons, ih, mul_one]
    fin_cases j
    · simp [one_eq_single_three, sub_mul, mul_sub, add_mul, mul_add]
      abel
    · simp [one_eq_single_three, sub_mul, mul_sub, add_mul, mul_add]

/-- Conjugation along any word sends `0` to `0` on the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_zero (v : Rˣ) (w : List (Fin 2)) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w 0 = 0 := by
  rw [braidConj_nat3]
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.foldr_cons, ih, mul_zero, zero_mul]

/-- The root vector `T₀(E₁)` of the non-simple positive root of `sl₃` is the matrix unit
`E₀₂` on the natural module. -/
theorem braidConj_nat3_zero_E (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [0] (nat3E R 1 1) =
      Matrix.single 0 2 1 := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The root vector `T₀(F₁)` of the non-simple negative root of `sl₃` is the matrix unit
`E₂₀` on the natural module. -/
theorem braidConj_nat3_zero_F (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [0] (nat3F R 1 1) =
      Matrix.single 2 0 1 := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The last root vector of the word `0, 1, 0`: `T₀ T₁ (E₀) = E₁`, the matrix unit `E₁₂` on
the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_zero_one_E (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [0, 1] (nat3E R 0 1) =
      Matrix.single 1 2 1 := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The last negative root vector of the word `0, 1, 0`: `T₀ T₁ (F₀) = F₁`, the matrix unit
`E₂₁` on the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_zero_one_F (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [0, 1] (nat3F R 0 1) =
      Matrix.single 2 1 1 := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The root vector `T₁(E₀)` of the non-simple positive root of `sl₃` along the word `1, 0, 1`:
`-v⁻¹` times the matrix unit `E₀₂` on the natural module. -/
theorem braidConj_nat3_one_E (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [1] (nat3E R 0 1) =
      -(((v⁻¹ : Rˣ) : R) • Matrix.single 0 2 1) := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The root vector `T₁(F₀)` of the non-simple negative root of `sl₃` along the word `1, 0, 1`:
`-v` times the matrix unit `E₂₀` on the natural module. -/
theorem braidConj_nat3_one_F (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [1] (nat3F R 0 1) =
      -((v : R) • Matrix.single 2 0 1) := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add, -Matrix.smul_single]

/-- The last root vector of the word `1, 0, 1`: `T₁ T₀ (E₁) = E₀`, the matrix unit `E₀₁` on
the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_one_zero_E (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [1, 0] (nat3E R 1 1) =
      Matrix.single 0 1 1 := by
  rw [braidConj_nat3]
  simp [nat3E, sub_mul, mul_sub, add_mul, mul_add]

/-- The last negative root vector of the word `1, 0, 1`: `T₁ T₀ (F₁) = F₀`, the matrix unit
`E₁₀` on the natural module of quantum `sl₃`. -/
theorem braidConj_nat3_one_zero_F (v : Rˣ) :
    braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [1, 0] (nat3F R 1 1) =
      Matrix.single 1 0 1 := by
  rw [braidConj_nat3]
  simp [nat3F, sub_mul, mul_sub, add_mul, mul_add]

/-- The factor of one letter in the product formula on the natural module of quantum `sl₃`:
the terms `t ≥ 2` vanish, and the coefficient of the term `t = 1` is `v - v⁻¹`. -/
theorem finsum_smul_braidConj_tmul_nat3 (v : Rˣ) (w : List (Fin 2)) (i : Fin 2) :
    (∑ᶠ t : ℕ, (((v ^ (t * (t + 1) / 2) : Rˣ) : R) * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ t *
          qFactorial v t) •
        (braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3E R i t) ⊗ₜ[R]
          braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3F R i t))) =
      1 + ((v : R) - ((v⁻¹ : Rˣ) : R)) •
        (braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3E R i 1) ⊗ₜ[R]
          braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3F R i 1)) := by
  rw [finsum_nat_eq_sum_range _ 2 (fun t ht => by
    rw [nat3E_of_two_le R i ht, braidConj_nat3_zero, TensorProduct.zero_tmul, smul_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : nat3E R i 0 = 1 := rfl
  have f0 : nat3F R i 0 = 1 := rfl
  rw [e0, f0, braidConj_nat3_one, ← Algebra.TensorProduct.one_def]
  congr 1
  · simp [qFactorial]
  · congr 1
    have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := rfl
    rw [h1, pow_one, pow_one]
    simp [qFactorial, qInt]
    have h := v.mul_inv
    linear_combination (-((v⁻¹ : Rˣ) : R)) * h

/-- The product formula on the natural module of quantum `sl₃` along the two reduced words
`0, 1, 0` and `1, 0, 1` of the longest element: the diagonal factor times
`1 + (v - v⁻¹) (E₀₁ ⊗ E₁₀ + E₀₂ ⊗ E₂₀ + E₁₂ ⊗ E₂₁)`, for both words. -/
theorem rMatrix_nat3_eq (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R) (v : Rˣ) {w : List (Fin 2)}
    (hw : w = [0, 1, 0] ∨ w = [1, 0, 1]) :
    rMatrixFormula χ (fun _ : Fin 2 => v) (nat3E R) (nat3F R) (nat3W R) (nat3E R) (nat3F R) (nat3W R)
        w =
      (∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W R x.1 ⊗ₜ[R] nat3W R x.2)) *
        (1 + ((v : R) - ((v⁻¹ : Rˣ) : R)) •
          (Matrix.single 0 1 1 ⊗ₜ[R] Matrix.single 1 0 1 +
            Matrix.single 0 2 1 ⊗ₜ[R] Matrix.single 2 0 1 +
            Matrix.single 1 2 1 ⊗ₜ[R] Matrix.single 2 1 1)) := by
  have e01 : nat3E R 0 1 = Matrix.single 0 1 1 := rfl
  have f01 : nat3F R 0 1 = Matrix.single 1 0 1 := rfl
  have e11 : nat3E R 1 1 = Matrix.single 1 2 1 := rfl
  have f11 : nat3F R 1 1 = Matrix.single 2 1 1 := rfl
  have hnil : ∀ x, braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [] x = x := fun _ => rfl
  rw [rMatrixFormula]
  congr 1
  rcases hw with rfl | rfl
  · simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, finsum_smul_braidConj_tmul_nat3, Fin.val_zero, Fin.val_succ,
      List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceAdd, hnil, braidConj_nat3_zero_E, braidConj_nat3_zero_F,
      braidConj_nat3_zero_one_E, braidConj_nat3_zero_one_F]
    simp only [e01, f01, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, smul_add]
    simp [-Matrix.smul_single]
    abel
  · simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, finsum_smul_braidConj_tmul_nat3, Fin.val_zero, Fin.val_succ,
      List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceAdd, hnil, braidConj_nat3_one_E, braidConj_nat3_one_F,
      braidConj_nat3_one_zero_E, braidConj_nat3_one_zero_F]
    simp only [e11, f11, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, smul_add]
    simp [-Matrix.smul_single]
    have hneg : (-(((v⁻¹ : Rˣ) : R) • Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : R))) ⊗ₜ[R]
        (-((v : R) • Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : R))) =
        Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : R) ⊗ₜ[R]
          Matrix.single (2 : Fin 3) (0 : Fin 3) (1 : R) := by
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg, TensorProduct.smul_tmul_smul,
        Units.inv_mul, one_smul]
    rw [hneg]
    abel

end WeightData

end QuantumGroup
