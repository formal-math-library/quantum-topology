/-
The R-matrix of quantum `sl₂` on a highest weight vector.
-/
import Canon.Lemmas.QuantumSl2.Dual
import Canon.Lemmas.QuantumSl2.RMatrix

/-!
# The R-matrix of quantum `sl₂` on a highest weight vector

On a basis vector `v` of a weight module that `E` kills, the quasi-R-matrix acts on `v ⊗ w` as
the identity (`QuantumSl2.WeightModuleB.theta_apply_of_E_eq_zero`), so that the braiding of the
module with its dual sends `v ⊗ v*` to `s ^ (-m ^ 2) v* ⊗ v`, where `m` is the weight of `v`
(`QuantumSl2.WeightModuleB.braidingMatrix_dual_apply_of_E_eq_zero`).  The highest weight vector
`v₀` of a Weyl module is such a vector.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory WeightModuleB

open scoped Kronecker

universe u

variable {k : Type u} [Field k]

namespace WeightModuleB

/-- Powers of a matrix with a zero column have the same zero column. -/
theorem pow_apply_of_col_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι k)
    (a : ι) (h : ∀ i, M i a = 0) (r : ℕ) (i : ι) :
    (M ^ r) i a = if r = 0 then (if i = a then 1 else 0) else 0 := by
  cases r with
  | zero => simp [Matrix.one_apply]
  | succ r =>
    rw [pow_succ, Matrix.mul_apply, if_neg (Nat.succ_ne_zero r)]
    exact Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero]

/-- The quasi-R-matrix fixes `v ⊗ w` when `E` kills the basis vector `v`. -/
theorem theta_apply_of_E_eq_zero {q : kˣ} (X Y : WeightModuleB q) (a : X.ι)
    (h : ∀ i, X.E i a = 0) (i : X.ι) (j j' : Y.ι) :
    theta X Y (i, j) (a, j') = if i = a ∧ j = j' then 1 else 0 := by
  have hN : 0 < Fintype.card X.ι := Fintype.card_pos_iff.mpr ⟨a⟩
  obtain ⟨N, hN'⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [theta_def, qExp_smul_kronecker, hN', Matrix.sum_apply, Finset.sum_range_succ']
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, pow_apply_of_col_eq_zero X.E a h,
    Nat.succ_ne_zero, if_false, zero_mul, smul_zero, Finset.sum_const_zero, zero_add,
    pow_zero, qExpCoeff_zero, mul_one, one_smul, Matrix.one_apply]
  by_cases hi : i = a <;> by_cases hj : j = j' <;> simp [hi, hj]

/-- `E` kills the highest weight vector `v₀` of a Weyl module. -/
theorem weylModule_E_apply_zero (q : kˣ) (n : ℕ) (i : Fin (n + 1)) :
    (weylModule q n).E i (0 : Fin (n + 1)) = 0 :=
  (if_neg (Nat.succ_ne_zero (i : ℕ)).symm :
    (if ((0 : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 then QuantumGroup.qInt q ((n : ℤ) - (i : ℕ))
      else 0) = 0)

variable {s : kˣ}

/-- The braiding of a weight module with its dual sends `v ⊗ v*` to `s ^ (-m ^ 2) v* ⊗ v` when
`E` kills the basis vector `v` of weight `m`: the coefficient of `w* ⊗ w` in the image, for a
basis vector `w`, is `s ^ (-m ^ 2)` for `w = v` and `0` otherwise. -/
theorem braidingMatrix_dual_apply_of_E_eq_zero (X : WeightModuleB (s ^ 2)) (a : X.ι)
    (h : ∀ i, X.E i a = 0) (b : X.ι) :
    braidingMatrix X X.dual (b, b) (a, a) =
      if b = a then ((s ^ (-(X.wt a * X.wt a)) : kˣ) : k) else 0 := by
  rw [braidingMatrix_apply, rMatrix_apply, theta_apply_of_E_eq_zero X X.dual a h]
  by_cases hb : b = a
  · subst hb
    simp
  · simp [hb]

end WeightModuleB

end QuantumSl2
