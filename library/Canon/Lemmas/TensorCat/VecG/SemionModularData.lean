import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# The modular data of the semion

The S-matrix `TensorCat.dualSMatrix` of the semion category has rows `1, 1` and `1, -1`, and its
T-matrix `TensorCat.twistMatrix` is `diag (1, i)`, of order four.  The two matrices do not
commute, even up to a scalar, and no power `T ^ n` with `i ^ n ≠ 1` is a scalar matrix.

* `TensorCat.VecG.dualSMatrix_semion`, `TensorCat.VecG.twistMatrix_semion`: the entries.
* `TensorCat.VecG.orderOf_twistMatrix_semion`: the T-matrix has order four.
* `TensorCat.VecG.twistMatrix_mul_dualSMatrix_semion_ne_smul`,
  `TensorCat.VecG.twistMatrix_semion_pow_ne_smul_one`: the two facts on scalars.
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory Matrix groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The S-matrix of the semion category: the entry is `-1` on the pair of semions and `1`
elsewhere. -/
theorem dualSMatrix_semion (g h : Multiplicative (ZMod 2)) :
    dualSMatrix ℂ (twist semion) (semionClass g) (semionClass h) =
      if g = genTwo ∧ h = genTwo then -1 else 1 :=
  endScalar_sPairing_rightDual_semionClass g h

variable [DecidableEq SemionClass]

/-- The T-matrix of the semion category is diagonal, with the twists `1` of the unit object and
`i` of the semion. -/
theorem twistMatrix_semion (g h : Multiplicative (ZMod 2)) :
    twistMatrix ℂ (twist semion) (semionClass g) (semionClass h) =
      if g = h then (if g = genTwo then Complex.I else 1) else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, twistMatrix_apply_self, twistScalar_semionClass]
  · rw [if_neg hgh, twistMatrix_apply_ne]
    exact fun h' => hgh (semionClass_injective h')

/-- The product `T S` of the T-matrix and the S-matrix of the semion category is not a scalar
multiple of `S T`. -/
theorem twistMatrix_mul_dualSMatrix_semion_ne_smul [Fintype SemionClass] (c : ℂ) :
    twistMatrix ℂ (twist semion) * dualSMatrix ℂ (twist semion) ≠
      c • (dualSMatrix ℂ (twist semion) * twistMatrix ℂ (twist semion)) := by
  intro h
  have h11 := congrFun (congrFun h (semionClass 1)) (semionClass 1)
  have h1g := congrFun (congrFun h (semionClass 1)) (semionClass genTwo)
  rw [twistMatrix, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    twistScalar_semionClass, dualSMatrix_semion, if_neg one_ne_genTwo,
    if_neg fun h' => one_ne_genTwo h'.1, mul_one, smul_eq_mul, mul_one] at h11
  rw [twistMatrix, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    twistScalar_semionClass, twistScalar_semionClass, dualSMatrix_semion, if_neg one_ne_genTwo,
    if_neg fun h' => one_ne_genTwo h'.1, if_pos rfl, mul_one, smul_eq_mul, one_mul, ← h11,
    one_mul] at h1g
  have h2 := congrArg Complex.re h1g
  rw [Complex.one_re, Complex.I_re] at h2
  exact one_ne_zero h2

variable [Fintype SemionClass]

/-- A power of the T-matrix of the semion category is the identity exactly when that power of
the imaginary unit is `1`. -/
theorem twistMatrix_semion_pow_eq_one_iff (n : ℕ) :
    twistMatrix ℂ (twist semion) ^ n = 1 ↔ Complex.I ^ n = 1 := by
  rw [twistMatrix_pow_eq_one_iff]
  constructor
  · intro h
    have := h (semionClass genTwo)
    rwa [twistScalar_semionClass, if_pos rfl] at this
  · intro h a
    obtain ⟨g, rfl⟩ := semionClass_surjective a
    rw [twistScalar_semionClass]
    split_ifs
    · exact h
    · exact one_pow n

/-- The T-matrix of the semion category has order four. -/
theorem orderOf_twistMatrix_semion : orderOf (twistMatrix ℂ (twist semion)) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(twistMatrix_semion_pow_eq_one_iff 4).mpr Complex.I_pow_four, fun m hm hm0 => ?_⟩
  rw [Ne, twistMatrix_semion_pow_eq_one_iff]
  interval_cases m
  · simp [Complex.ext_iff]
  · rw [Complex.I_sq]
    norm_num
  · rw [pow_succ, Complex.I_sq]
    simp [Complex.ext_iff]

/-- A power `T ^ n` of the T-matrix of the semion category with `i ^ n ≠ 1` is not a scalar
matrix. -/
theorem twistMatrix_semion_pow_ne_smul_one {n : ℕ} (hn : Complex.I ^ n ≠ 1) (c : ℂ) :
    twistMatrix ℂ (twist semion) ^ n ≠ c • (1 : Matrix SemionClass SemionClass ℂ) := by
  intro h
  have h11 := congrFun (congrFun h (semionClass 1)) (semionClass 1)
  have hgg := congrFun (congrFun h (semionClass genTwo)) (semionClass genTwo)
  rw [twistMatrix_pow, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    twistScalar_semionClass, if_neg one_ne_genTwo, one_pow, smul_eq_mul, mul_one] at h11
  rw [twistMatrix_pow, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    twistScalar_semionClass, if_pos rfl, smul_eq_mul, mul_one, ← h11] at hgg
  exact hn hgg

end VecG

end TensorCat
