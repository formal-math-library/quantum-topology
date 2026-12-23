/-
The parameter of a quantum group at a level: its powers, its order and its values in small rank.
-/
import Canon.QuantumGroup.LevelParameter
import Canon.Lemmas.QuantumGroup.LevelArithmetic
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.QuantumInvariant.IndexQuotient

/-!
# The parameter of a quantum group at a level

Let `C` be a Cartan datum with lacing number `d`, dual Coxeter number `h^∨` and Cartan matrix of
determinant `D`, and let `s = exp (π i / (D d (k + h^∨)))` be its parameter at the level `k`,
`QuantumGroup.CartanDatum.levelRMatrixRoot C k`.

* `CartanDatum.levelRMatrixRoot_zpow_index`: `s ^ D = exp (π i / (d (k + h^∨)))` when `D ≠ 0`.
* `CartanDatum.isPrimitiveRoot_levelRMatrixRoot`, `CartanDatum.orderOf_levelRMatrixRoot`: when `d`
  and `D` are positive, as for a simple datum, `s` is a primitive root of unity of order
  `2 D d (k + h^∨)`; `CartanDatum.orderOf_levelRMatrixRoot_zpow_index_sq`: the square of
  `q = s ^ D` has the order `d (k + h^∨)`.
* `CartanDatum.levelRMatrixRoot_typeA_one`, `levelRMatrixRoot_typeA_two`, `levelRMatrixRoot_typeB2`,
  `levelRMatrixRoot_typeG2`: the values for the types `A₁`, `A₂`, `B₂` and `G₂`.
* `CartanDatum.levelRMatrixRoot_typeA_zpow_index`: for the type `A_n`, `s ^ D` is
  `exp (π i / (k + n + 1))`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The parameter at the level `k`, as a complex number. -/
theorem levelRMatrixRoot_val (k : ℕ) :
    (C.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)) :=
  congrArg Complex.exp (div_div _ _ _)

/-- When the determinant `D` of the Cartan matrix is not zero, the `D`-th power of the parameter
at the level `k` is `q = exp (π i / (d (k + h^∨)))`. -/
theorem levelRMatrixRoot_zpow_index (h : C.index ≠ 0) (k : ℕ) :
    ((C.levelRMatrixRoot k ^ C.index : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber))) := by
  rw [Units.val_zpow_eq_zpow_val, levelRMatrixRoot_val, ← Complex.exp_int_mul]
  congr 1
  have h' : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  by_cases h0 : ((C.lacingNumber : ℂ) * (k + C.dualCoxeterNumber)) = 0
  · simp [h0]
  · field_simp

/-- The parameter at the level `k` written with natural numbers: when the determinant `D` of the
Cartan matrix is not negative it is `exp (π i / N)` with `N = D d (k + h^∨)`. -/
theorem levelRMatrixRoot_val_natCast (hL : 0 ≤ C.index) (k : ℕ) :
    (C.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I /
      ((C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat : ℕ) : ℂ)) := by
  rw [levelRMatrixRoot_val]
  congr 2
  have h : ((C.index.toNat : ℤ) : ℂ) = (C.index : ℂ) := by rw [Int.toNat_of_nonneg hL]
  push_cast
  rw [← h]
  push_cast
  ring

/-- When the lacing number `d` and the determinant `D` of the Cartan matrix are positive, the
parameter at the level `k` is a primitive root of unity of order `2 D d (k + h^∨)`. -/
theorem isPrimitiveRoot_levelRMatrixRoot (hD : 0 < C.lacingNumber) (hL : 0 < C.index) (k : ℕ) :
    IsPrimitiveRoot (C.levelRMatrixRoot k)
      (2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat)) := by
  rw [← IsPrimitiveRoot.coe_units_iff, levelRMatrixRoot_val_natCast C hL.le]
  refine isPrimitiveRoot_exp_pi_mul_I_div (Nat.mul_ne_zero (Nat.mul_ne_zero hD.ne' ?_) ?_)
  · have := Nat.succ_pos (C.corootPairing C.highestRoot C.rho).toNat
    rw [dualCoxeterNumber]
    omega
  · exact (Int.pos_iff_toNat_pos.1 hL).ne'

/-- When the lacing number `d` and the determinant `D` of the Cartan matrix are positive, the
parameter at the level `k` has the order `2 D d (k + h^∨)`. -/
theorem orderOf_levelRMatrixRoot (hD : 0 < C.lacingNumber) (hL : 0 < C.index) (k : ℕ) :
    orderOf (C.levelRMatrixRoot k) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat) :=
  ((C.isPrimitiveRoot_levelRMatrixRoot hD hL k).eq_orderOf).symm

/-- For the Cartan datum of a simple Lie algebra the parameter at the level `k` has the order
`2 D d (k + h^∨)`. -/
theorem IsSimple.orderOf_levelRMatrixRoot {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ) :
    orderOf (C.levelRMatrixRoot k) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat) :=
  C.orderOf_levelRMatrixRoot hC.2.1.lacingNumber_pos (index_pos C hC.1) k

/-- For the Cartan datum of a simple Lie algebra the parameter at the level `k` is the root of
unity `exp (2 π i / N)` of its order `N`. -/
theorem IsSimple.levelRMatrixRoot_eq_exp_div_orderOf {C : CartanDatum I} (hC : C.IsSimple)
    (k : ℕ) :
    (C.levelRMatrixRoot k : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I / (orderOf (C.levelRMatrixRoot k) : ℕ)) := by
  have hL := index_pos C hC.1
  rw [hC.orderOf_levelRMatrixRoot k, C.levelRMatrixRoot_val_natCast hL.le]
  congr 1
  have h0 : C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat ≠ 0 := by
    refine Nat.mul_ne_zero (Nat.mul_ne_zero hC.2.1.lacingNumber_pos.ne' ?_)
      (Int.pos_iff_toNat_pos.1 hL).ne'
    have := Nat.succ_pos (C.corootPairing C.highestRoot C.rho).toNat
    rw [dualCoxeterNumber]
    omega
  have h1 : ((C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 h0
  push_cast at h1 ⊢
  field_simp

/-- When the lacing number `d` and the determinant `D` of the Cartan matrix are positive, the
square of `q = s ^ D`, for `s` the parameter at the level `k`, has the order `d (k + h^∨)`. -/
theorem orderOf_levelRMatrixRoot_zpow_index_sq (hD : 0 < C.lacingNumber) (hL : 0 < C.index)
    (k : ℕ) :
    orderOf ((C.levelRMatrixRoot k ^ C.index) ^ 2) =
      C.lacingNumber * (k + C.dualCoxeterNumber) := by
  have hn : C.index.toNat ≠ 0 := (Int.pos_iff_toNat_pos.1 hL).ne'
  have e : (C.levelRMatrixRoot k ^ C.index) ^ 2 = C.levelRMatrixRoot k ^ (C.index.toNat * 2) := by
    rw [pow_mul, ← zpow_natCast (C.levelRMatrixRoot k) C.index.toNat, Int.toNat_of_nonneg hL.le]
  rw [e, orderOf_pow_of_dvd (Nat.mul_ne_zero hn two_ne_zero)
    (by rw [C.orderOf_levelRMatrixRoot hD hL k]
        exact ⟨C.lacingNumber * (k + C.dualCoxeterNumber), by ring⟩),
    C.orderOf_levelRMatrixRoot hD hL k]
  have h2 : 2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat) =
      C.lacingNumber * (k + C.dualCoxeterNumber) * (C.index.toNat * 2) := by ring
  rw [h2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (Nat.mul_ne_zero hn two_ne_zero))]

/-- For the Cartan datum of a simple Lie algebra the square of `q = s ^ D`, for `s` the
parameter at the level `k`, has the order `d (k + h^∨)`. -/
theorem IsSimple.orderOf_levelRMatrixRoot_zpow_index_sq {C : CartanDatum I} (hC : C.IsSimple)
    (k : ℕ) :
    orderOf ((C.levelRMatrixRoot k ^ C.index) ^ 2) = C.lacingNumber * (k + C.dualCoxeterNumber) :=
  C.orderOf_levelRMatrixRoot_zpow_index_sq hC.2.1.lacingNumber_pos (index_pos C hC.1) k

/-- When the lacing number `d` and the determinant `D` of the Cartan matrix are positive, the
power `q = s ^ D` of the parameter at the level `k` has the order `2 d (k + h^∨)`. -/
theorem orderOf_levelRMatrixRoot_zpow_index (hD : 0 < C.lacingNumber) (hL : 0 < C.index) (k : ℕ) :
    orderOf (C.levelRMatrixRoot k ^ C.index) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber)) := by
  have hn : C.index.toNat ≠ 0 := (Int.pos_iff_toNat_pos.1 hL).ne'
  have e : C.levelRMatrixRoot k ^ C.index = C.levelRMatrixRoot k ^ C.index.toNat := by
    rw [← zpow_natCast (C.levelRMatrixRoot k) C.index.toNat, Int.toNat_of_nonneg hL.le]
  rw [e, orderOf_pow_of_dvd hn
    (by rw [C.orderOf_levelRMatrixRoot hD hL k]
        exact ⟨2 * (C.lacingNumber * (k + C.dualCoxeterNumber)), by ring⟩),
    C.orderOf_levelRMatrixRoot hD hL k]
  have h2 : 2 * (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index.toNat) =
      2 * (C.lacingNumber * (k + C.dualCoxeterNumber)) * C.index.toNat := by ring
  rw [h2, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

/-- For the Cartan datum of a simple Lie algebra the power `q = s ^ D` of the parameter at the
level `k` has the order `2 d (k + h^∨)`. -/
theorem IsSimple.orderOf_levelRMatrixRoot_zpow_index {C : CartanDatum I} (hC : C.IsSimple)
    (k : ℕ) :
    orderOf (C.levelRMatrixRoot k ^ C.index) = 2 * (C.lacingNumber * (k + C.dualCoxeterNumber)) :=
  C.orderOf_levelRMatrixRoot_zpow_index hC.2.1.lacingNumber_pos (index_pos C hC.1) k

/-- For the Cartan datum of a simple Lie algebra the parameters at two different levels are
different. -/
theorem IsSimple.levelRMatrixRoot_injective {C : CartanDatum I} (hC : C.IsSimple) :
    Function.Injective C.levelRMatrixRoot := by
  intro k k' h
  have e := congrArg orderOf h
  rw [hC.orderOf_levelRMatrixRoot, hC.orderOf_levelRMatrixRoot] at e
  have hD := hC.2.1.lacingNumber_pos
  have hn : 0 < C.index.toNat := Int.pos_iff_toNat_pos.1 (index_pos C hC.1)
  have e1 := Nat.eq_of_mul_eq_mul_right hn (Nat.eq_of_mul_eq_mul_left two_pos e)
  have e2 := Nat.eq_of_mul_eq_mul_left hD e1
  omega

omit [DecidableEq I] in
/-- For the Cartan datum of a simple Lie algebra the number `d (k + h^∨)` is at least `1`, as a
real number. -/
theorem IsSimple.one_le_levelOrder {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ) :
    (1 : ℝ) ≤ C.lacingNumber * (k + C.dualCoxeterNumber) := by
  have hd : (1 : ℕ) ≤ C.lacingNumber := hC.2.1.lacingNumber_pos
  have hh : (1 : ℕ) ≤ k + C.dualCoxeterNumber := by
    rw [dualCoxeterNumber]
    omega
  exact_mod_cast Nat.mul_le_mul hd hh

/-- For the Cartan datum of a simple Lie algebra the argument of the parameter at the level `k`
is `π / (D d (k + h^∨))`. -/
theorem IsSimple.arg_levelRMatrixRoot {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ) :
    Complex.arg (C.levelRMatrixRoot k : ℂ) =
      Real.pi / (C.index * (C.lacingNumber * (k + C.dualCoxeterNumber))) := by
  have hD : (1 : ℝ) ≤ (C.index : ℝ) := by exact_mod_cast index_pos C hC.1
  have hM : (1 : ℝ) ≤ C.index * (C.lacingNumber * (k + C.dualCoxeterNumber)) :=
    one_le_mul_of_one_le_of_one_le hD (hC.one_le_levelOrder k)
  have e : (Real.pi : ℂ) * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index) =
      ((Real.pi / (C.index * (C.lacingNumber * (k + C.dualCoxeterNumber))) : ℝ) : ℂ) *
        Complex.I := by
    push_cast
    ring
  have h0 : 0 < Real.pi / (C.index * (C.lacingNumber * (k + C.dualCoxeterNumber))) :=
    div_pos Real.pi_pos (zero_lt_one.trans_le hM)
  have h1 : Real.pi / (C.index * (C.lacingNumber * (k + C.dualCoxeterNumber))) ≤ Real.pi :=
    div_le_self Real.pi_pos.le hM
  rw [levelRMatrixRoot_val, e, ← Complex.log_im,
    Complex.log_exp (by rw [Complex.mul_I_im, Complex.ofReal_re]; linarith [Real.pi_pos])
      (by rw [Complex.mul_I_im, Complex.ofReal_re]; exact h1), Complex.mul_I_im, Complex.ofReal_re]

/-- For the Cartan datum of a simple Lie algebra the parameter at the level `k` is, of the `D`-th
roots of `q = exp (π i / (d (k + h^∨)))`, the one of least non-negative argument. -/
theorem IsSimple.arg_levelRMatrixRoot_le {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ) {z : ℂ}
    (hz : 0 ≤ z.arg)
    (hzq : z ^ C.index =
      Complex.exp (Real.pi * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber)))) :
    (C.levelRMatrixRoot k : ℂ).arg ≤ z.arg := by
  have hD : (1 : ℝ) ≤ (C.index : ℝ) := by exact_mod_cast index_pos C hC.1
  have hN := hC.one_le_levelOrder k
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_zpow _ (index_pos C hC.1).ne'] at hzq
    exact Complex.exp_ne_zero _ hzq.symm
  rw [← Complex.exp_log hz0, ← Complex.exp_int_mul, Complex.exp_eq_exp_iff_exists_int] at hzq
  obtain ⟨n, hn⟩ := hzq
  have e : (C.index : ℝ) * z.arg =
      Real.pi / (C.lacingNumber * (k + C.dualCoxeterNumber)) + n * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    have e' : (Real.pi : ℂ) * Complex.I / (C.lacingNumber * (k + C.dualCoxeterNumber)) =
        ((Real.pi / (C.lacingNumber * (k + C.dualCoxeterNumber)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e'] at h
    simpa [Complex.log_im, -Complex.ofReal_div] using h
  have hq : Real.pi / (C.lacingNumber * (k + C.dualCoxeterNumber)) ≤ Real.pi :=
    div_le_self Real.pi_pos.le hN
  have hDz : 0 ≤ (C.index : ℝ) * z.arg := mul_nonneg (zero_le_one.trans hD) hz
  have hn0 : 0 ≤ n := by
    by_contra hneg
    have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hneg)
    nlinarith [mul_le_mul_of_nonneg_right hn1 (mul_nonneg zero_le_two Real.pi_pos.le),
      Real.pi_pos]
  have hn2 : (0 : ℝ) ≤ n * (2 * Real.pi) :=
    mul_nonneg (Int.cast_nonneg hn0) (mul_nonneg zero_le_two Real.pi_pos.le)
  rw [hC.arg_levelRMatrixRoot, mul_comm (C.index : ℝ), ← div_div,
    div_le_iff₀ (zero_lt_one.trans_le hD)]
  linarith

/-- A Cartan datum whose Cartan matrix is singular has the parameter `1` at every level. -/
theorem levelRMatrixRoot_of_index_eq_zero (hC : C.index = 0) (k : ℕ) :
    C.levelRMatrixRoot k = 1 := by
  apply Units.ext
  rw [levelRMatrixRoot_val, hC]
  simp

/-- A Cartan datum that is not indecomposable has the parameter `1` at every level. -/
theorem levelRMatrixRoot_of_not_isIndecomposable (hC : ¬ C.IsIndecomposable) (k : ℕ) :
    C.levelRMatrixRoot k = 1 := by
  apply Units.ext
  rw [levelRMatrixRoot_val, lacingNumber_of_not_isIndecomposable hC]
  simp

/-! ### Small rank -/

/-- The parameter of `sl₂` at the level `k` is `exp (π i / (2 (k + 2)))`. -/
theorem levelRMatrixRoot_typeA_one (k : ℕ) :
    ((typeA 1).levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (k + 2))) := by
  rw [levelRMatrixRoot_val, typeA1_lacingNumber, typeA1_dualCoxeterNumber, typeA1_index]
  congr 1
  push_cast
  ring

/-- The parameter of `sl₃` at the level `k` is `exp (π i / (3 (k + 3)))`. -/
theorem levelRMatrixRoot_typeA_two (k : ℕ) :
    ((typeA 2).levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (3 * (k + 3))) := by
  rw [levelRMatrixRoot_val, typeA2_lacingNumber, typeA2_dualCoxeterNumber, typeA2_index]
  congr 1
  push_cast
  ring

/-- The parameter of type `B₂` at the level `k` is `exp (π i / (4 (k + 3)))`: the lacing number
is `2`, the dual Coxeter number `3` and the determinant of the Cartan matrix `2`. -/
theorem levelRMatrixRoot_typeB2 (k : ℕ) :
    (typeB2.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (4 * (k + 3))) := by
  rw [levelRMatrixRoot_val, typeB2_lacingNumber, typeB2_dualCoxeterNumber, typeB2_index]
  congr 1
  push_cast
  ring

/-- The parameter of type `G₂` at the level `k` is `exp (π i / (3 (k + 4)))`: the lacing number
is `3`, the dual Coxeter number `4` and the determinant of the Cartan matrix `1`. -/
theorem levelRMatrixRoot_typeG2 (k : ℕ) :
    (typeG2.levelRMatrixRoot k : ℂ) = Complex.exp (Real.pi * Complex.I / (3 * (k + 4))) := by
  rw [levelRMatrixRoot_val, typeG2_lacingNumber, typeG2_dualCoxeterNumber, typeG2_index]
  congr 1
  push_cast
  ring

/-- For the type `A_n` with `n ≥ 1`, that is for `sl_{n+1}`, the power `q = s ^ D` of the
parameter at the level `k` is `exp (π i / (k + n + 1))`. -/
theorem levelRMatrixRoot_typeA_zpow_index {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (((typeA n).levelRMatrixRoot k ^ (typeA n).index : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I / (k + n + 1)) := by
  rw [levelRMatrixRoot_zpow_index _ (index_pos _ (isFiniteType_typeA n)).ne', typeA_lacingNumber hn,
    typeA_dualCoxeterNumber]
  congr 1
  push_cast
  ring

end CartanDatum

end QuantumGroup
