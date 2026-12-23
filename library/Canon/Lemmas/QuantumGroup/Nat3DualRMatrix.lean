/-
The product formula for the R-matrix on the natural module of quantum `sl₃` and its dual, along
both words.
-/
import Canon.Lemmas.QuantumGroup.Nat3RMatrix
import Canon.Lemmas.QuantumGroup.WeightDataDual

/-!
# The R-matrix of the natural module of quantum `𝔰𝔩₃` and its dual along both reduced words

For the weight data of the natural module of quantum `sl₃` (`WeightData.nat3E`, `nat3F`, `nat3W`)
and of its dual (`WeightData.dual3E`, `dual3F`, `dual3W`) over a commutative ring, with any unit
`v`:

* `braidConj_dual3`: conjugation by the braid elements of the dual along a word is conjugation by
  those of the natural module along the word with the two indices exchanged;
* `rMatrix_nat3_dual3_eq`: the product formula `QuantumGroup.rMatrixFormula` has the same value along
  the two reduced words `0, 1, 0` and `1, 0, 1` of the longest element, the diagonal factor times
  `1 + (v - v⁻¹) (E₀₁ ⊗ E₂₁ + E₁₂ ⊗ E₁₀ - v⁻¹ E₀₂ ⊗ E₂₀)`.  On this pair of modules the factors of
  the three positive roots do not commute, so that the value depends on their order.
-/

namespace QuantumGroup

namespace WeightData

open TensorProduct

variable {R : Type*} [CommRing R]

/-- The coordinate projections of the dual of the natural module of quantum `sl₃` are those of
the natural module for the other index. -/
theorem coordProj_dual3 (i : Fin 2) (n : ℤ) :
    coordProj (dual3W R) i n = coordProj (nat3W R) i.rev n := by
  rw [coordProj, coordProj]
  refine finsum_mem_eq_of_bijOn (fun μ : Fin 2 → ℤ => μ ∘ Fin.rev) ⟨?_, ?_, ?_⟩ fun μ _ => rfl
  · intro μ hμ
    simpa using hμ
  · intro μ _ ν _ h
    funext j
    simpa using congrFun h j.rev
  · intro ν hν
    refine ⟨ν ∘ Fin.rev, ?_, ?_⟩
    · simpa using hν
    · funext j
      simp

/-- Conjugation by the braid elements of the dual along a word is conjugation by the braid
elements of the natural module along the word with the two indices exchanged. -/
theorem braidConj_dual3 (v : Rˣ) (w : List (Fin 2)) (x : Matrix (Fin 3) (Fin 3) R) :
    braidConj (fun _ => v) (dual3E R) (dual3F R) (dual3W R) w x =
      braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) (w.map Fin.rev) x := by
  rw [braidConj, braidConj, List.foldr_map]
  congr 1
  funext i y
  have h1 : coordProj (dual3W R) i = coordProj (nat3W R) i.rev :=
    funext fun n => coordProj_dual3 i n
  rw [h1]
  rfl

/-- The factor of one letter in the product formula on the natural module of quantum `sl₃` and
its dual: the terms `t ≥ 2` vanish, and the coefficient of the term `t = 1` is `v - v⁻¹`. -/
theorem finsum_smul_braidConj_tmul_nat3_dual3 (v : Rˣ) (w : List (Fin 2)) (i : Fin 2) :
    (∑ᶠ t : ℕ, (((v ^ (t * (t + 1) / 2) : Rˣ) : R) * (1 - ((v ^ (-2 : ℤ) : Rˣ) : R)) ^ t *
          qFactorial v t) •
        (braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3E R i t) ⊗ₜ[R]
          braidConj (fun _ => v) (dual3E R) (dual3F R) (dual3W R) w (dual3F R i t))) =
      1 + ((v : R) - ((v⁻¹ : Rˣ) : R)) •
        (braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) w (nat3E R i 1) ⊗ₜ[R]
          braidConj (fun _ => v) (dual3E R) (dual3F R) (dual3W R) w (dual3F R i 1)) := by
  rw [finsum_nat_eq_sum_range _ 2 (fun t ht => by
    rw [nat3E_of_two_le R i ht, braidConj_nat3_zero, TensorProduct.zero_tmul, smul_zero])]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : nat3E R i 0 = 1 := rfl
  have f0 : dual3F R i 0 = 1 := rfl
  rw [e0, f0, braidConj_nat3_one, braidConj_dual3, braidConj_nat3_one,
    ← Algebra.TensorProduct.one_def]
  congr 1
  · simp [qFactorial]
  · congr 1
    have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := rfl
    rw [h1, pow_one, pow_one]
    simp [qFactorial, qInt]
    have h := v.mul_inv
    linear_combination (-((v⁻¹ : Rˣ) : R)) * h

/-- The product formula on the natural module of quantum `sl₃` and its dual along the two reduced
words `0, 1, 0` and `1, 0, 1` of the longest element: the diagonal factor times
`1 + (v - v⁻¹) (E₀₁ ⊗ E₂₁ + E₁₂ ⊗ E₁₀ - v⁻¹ E₀₂ ⊗ E₂₀)`, for both words.  Here the factors of the
three roots do not commute: along `0, 1, 0` the factors of the first and of the last root
multiply to `(v - v⁻¹)² E₀₂ ⊗ E₂₀`, which with the term `-v (v - v⁻¹)` of the middle root gives
the coefficient `-v⁻¹ (v - v⁻¹)`; along `1, 0, 1` the middle root alone gives it.  The product
in the opposite order would give `-v (v - v⁻¹)`. -/
theorem rMatrix_nat3_dual3_eq (χ : (Fin 2 → ℤ) → (Fin 2 → ℤ) → R) (v : Rˣ) {w : List (Fin 2)}
    (hw : w = [0, 1, 0] ∨ w = [1, 0, 1]) :
    rMatrixFormula χ (fun _ : Fin 2 => v) (nat3E R) (nat3F R) (nat3W R) (dual3E R) (dual3F R)
        (dual3W R) w =
      (∑ᶠ x : (Fin 2 → ℤ) × (Fin 2 → ℤ), χ x.1 x.2 • (nat3W R x.1 ⊗ₜ[R] dual3W R x.2)) *
        (1 + ((v : R) - ((v⁻¹ : Rˣ) : R)) •
          (Matrix.single 0 1 1 ⊗ₜ[R] Matrix.single 2 1 1 +
            Matrix.single 1 2 1 ⊗ₜ[R] Matrix.single 1 0 1 -
            ((v⁻¹ : Rˣ) : R) • (Matrix.single 0 2 1 ⊗ₜ[R] Matrix.single 2 0 1))) := by
  have e01 : nat3E R 0 1 = Matrix.single 0 1 1 := rfl
  have e11 : nat3E R 1 1 = Matrix.single 1 2 1 := rfl
  have g01 : dual3F R 0 1 = nat3F R 1 1 := rfl
  have g11 : dual3F R 1 1 = nat3F R 0 1 := rfl
  have hnil : ∀ x, braidConj (fun _ => v) (nat3E R) (nat3F R) (nat3W R) [] x = x := fun _ => rfl
  have f01' : nat3F R 1 1 = Matrix.single 2 1 1 := rfl
  have f11' : nat3F R 0 1 = Matrix.single 1 0 1 := rfl
  have r0 : (Fin.rev 0 : Fin 2) = 1 := rfl
  have r1 : (Fin.rev 1 : Fin 2) = 0 := rfl
  rw [rMatrixFormula]
  congr 1
  rcases hw with rfl | rfl
  · simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, finsum_smul_braidConj_tmul_nat3_dual3, Fin.val_zero, Fin.val_succ,
      List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceAdd]
    simp only [braidConj_dual3, List.map_cons, List.map_nil, r0, r1, g01, g11, hnil,
      braidConj_nat3_zero_E, braidConj_nat3_zero_one_E, braidConj_nat3_one_F,
      braidConj_nat3_one_zero_F]
    simp only [e01, f01', TensorProduct.tmul_neg, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_add, smul_neg, mul_neg, neg_mul,
      smul_sub]
    simp [-Matrix.smul_single]
    simp only [← TensorProduct.smul_tmul', smul_smul]
    match_scalars <;> ring
  · simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_nil, mul_one, finsum_smul_braidConj_tmul_nat3_dual3, Fin.val_zero, Fin.val_succ,
      List.take_zero, List.take_succ_cons, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, Nat.reduceAdd]
    simp only [braidConj_dual3, List.map_cons, List.map_nil, r0, r1, g01, g11, hnil,
      braidConj_nat3_one_E, braidConj_nat3_one_zero_E, braidConj_nat3_zero_F,
      braidConj_nat3_zero_one_F]
    simp only [e11, f11', TensorProduct.neg_tmul, TensorProduct.smul_tmul', mul_add, add_mul,
      mul_one, one_mul, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      smul_add, smul_neg, mul_neg, neg_mul, smul_sub]
    simp [-Matrix.smul_single]
    simp only [← TensorProduct.smul_tmul', smul_smul]
    match_scalars <;> ring

end WeightData

end QuantumGroup
