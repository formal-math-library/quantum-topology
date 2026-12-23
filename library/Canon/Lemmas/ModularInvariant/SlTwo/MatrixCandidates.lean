import Canon.Lemmas.ModularInvariant.SlTwo.Matrix

/-!
# The candidate matrices on labels

The matrices of types `A`, `D`, `E₆`, `E₇` and `E₈` on the labels `0, …, k` are the candidates on
shifted labels.

## Main results

* `ModularInvariant.SlTwo.toMatrix_candA`, `ModularInvariant.SlTwo.toMatrix_candD`,
  `ModularInvariant.SlTwo.toMatrix_candE6`, `ModularInvariant.SlTwo.toMatrix_candE7`,
  `ModularInvariant.SlTwo.toMatrix_candE8`.
-/

open Matrix

namespace ModularInvariant.SlTwo

/-- An indicator vector at a label. -/
theorem labelVector_mul_labelVector (k : ℕ) (J K : Finset ℕ) (a b : Fin (k + 1)) :
    AffineSl2.labelVector k J a * AffineSl2.labelVector k K b =
      (block (J.image (· + 1)) (K.image (· + 1)) (a + 1) (b + 1) : ℂ) :=
  ite_mem_mul_ite_mem J K a b

/-- Type `A`. -/
theorem toMatrix_candA (k : ℕ) : toMatrix k candA = 1 := by
  ext a b; simp [toMatrix, candA, Matrix.one_apply, Fin.ext_iff]

/-- Type `D` at even levels. -/
theorem toMatrix_candD {k : ℕ} (hk : Even k) :
    toMatrix k (candD (k + 2)) = AffineSl2.dSeriesMatrix k := by
  ext a b
  obtain ⟨j, rfl⟩ := hk
  simp only [toMatrix, candD, AffineSl2.dSeriesMatrix, Matrix.of_apply, Fin.ext_iff,
    Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> (try push_cast) <;> first | omega | norm_num

/-- Type `E₆`. -/
theorem toMatrix_candE6 : toMatrix 10 candE6 = AffineSl2.exceptionalE6 := by
  ext a b
  simp only [toMatrix, candE6, AffineSl2.exceptionalE6, Matrix.of_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, labelVector_mul_labelVector, Int.cast_add]
  simp [Finset.image_insert, Finset.image_singleton]

/-- Type `E₇`. -/
theorem toMatrix_candE7 : toMatrix 16 candE7 = AffineSl2.exceptionalE7 := by
  ext a b
  simp only [toMatrix, candE7, AffineSl2.exceptionalE7, Matrix.of_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, labelVector_mul_labelVector, Int.cast_add]
  simp [Finset.image_insert, Finset.image_singleton]

/-- Type `E₈`. -/
theorem toMatrix_candE8 : toMatrix 28 candE8 = AffineSl2.exceptionalE8 := by
  ext a b
  simp only [toMatrix, candE8, AffineSl2.exceptionalE8, Matrix.of_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, labelVector_mul_labelVector, Int.cast_add]
  simp [Finset.image_insert, Finset.image_singleton]

end ModularInvariant.SlTwo
