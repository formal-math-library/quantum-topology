/-
The root of unity `exp(πi/(dκD))` of the modular category of tilting modules.
-/
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.Tilting.Linkage.Separation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The root of unity of the modular category of tilting modules

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `d`, let `D` be the
determinant of its Cartan matrix and `κ` an integer at least the dual Coxeter number.  The
complex number `s = exp(πi/(dκD))` is a root of unity of order `2 d κ D`, and the square of
`q = s ^ D` has order `d κ` (`Tilting.orderOf_of_eq_exp`).  As `d κ ≥ 2`, the root of unity `q`
is neither `1` nor `-1`.

## Main statements

* `QuantumGroup.CartanDatum.IsSimple.lacingNumber_pos`,
  `QuantumGroup.CartanDatum.IsSimple.two_le_dualCoxeterNumber`: the lacing number of a simple Lie
  algebra is positive and its dual Coxeter number is at least `2`.
* `Tilting.orderOf_eq_of_coe_eq_exp`: a complex unit `exp(πi/n)` has order `2 |n|`.
* `Tilting.orderOf_of_eq_exp`: the orders of `s` and of `(s ^ D) ^ 2`.
* `Tilting.isOfFinOrder_zpow_index_of_eq_exp`, `Tilting.zpow_index_ne_one_of_eq_exp`,
  `Tilting.zpow_index_ne_neg_one_of_eq_exp`: `s ^ D` is a root of unity other than `1`, `-1`;
  `Tilting.pow_index_ne` is the three together.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The lacing number of the Cartan datum of a simple Lie algebra is positive. -/
theorem IsSimple.lacingNumber_pos (hC : C.IsSimple) : 0 < C.lacingNumber := by
  obtain ⟨i₀, -, h⟩ := hC.exists_lacingNumber_eq_d
  rw [h]
  exact C.d_pos i₀

/-- The dual Coxeter number of the Cartan datum of a simple Lie algebra is at least `2`: it is
one more than the sum of the comarks, which are positive. -/
theorem IsSimple.two_le_dualCoxeterNumber (hC : C.IsSimple) : 2 ≤ C.dualCoxeterNumber := by
  classical
  obtain ⟨i⟩ := hC.2.1.1
  rw [← C.dualCoxeterNumberOfComarks_eq_dualCoxeterNumber, dualCoxeterNumberOfComarks]
  have h1 := C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1) i
  have h2 : C.comark i ≤ ∑ j, C.comark j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end QuantumGroup.CartanDatum

namespace Tilting

open QuantumGroup

/-- A unit of `ℂ` with the value `exp(πi/n)`, for an integer `n ≠ 0`, has order `2 |n|`. -/
theorem orderOf_eq_of_coe_eq_exp {s : ℂˣ} {n : ℤ} (hn : n ≠ 0)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / n)) : orderOf s = 2 * n.natAbs := by
  have hm : 2 * n.natAbs ≠ 0 := mul_ne_zero two_ne_zero (Int.natAbs_ne_zero.mpr hn)
  have hprim := Complex.isPrimitiveRoot_exp (2 * n.natAbs) hm
  have hmC : ((n.natAbs : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have harg : 2 * (Real.pi : ℂ) * Complex.I / ((2 * n.natAbs : ℕ) : ℂ) =
      Real.pi * Complex.I / (n.natAbs : ℂ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [harg] at hprim
  refine (IsPrimitiveRoot.eq_orderOf (IsPrimitiveRoot.coe_units_iff.mp ?_)).symm
  rw [hs]
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.natAbs_natCast, Int.cast_natCast]
    exact hprim
  · have : Complex.exp (Real.pi * Complex.I / ((n : ℤ) : ℂ)) =
        (Complex.exp (Real.pi * Complex.I / (n.natAbs : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, div_neg]
    rw [this]
    exact hprim.inv

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The root of unity of the modular category of tilting modules.**  For the Cartan datum of a
simple Lie algebra with lacing number `d` and index `D`, and `κ` at least the dual Coxeter
number, `s = exp(πi/(dκD))` has order `2 d κ D`, and the square of `q = s ^ D` has order
`d κ`. -/
theorem orderOf_of_eq_exp (hC : C.IsSimple) {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    orderOf s = 2 * (C.lacingNumber * κ) * C.index.natAbs ∧
      orderOf ((s ^ C.index) ^ 2) = C.lacingNumber * κ := by
  have hD : 0 < C.index := C.index_pos hC.1
  have hκ0 : 0 < κ := lt_of_lt_of_le (by decide) (hC.two_le_dualCoxeterNumber.trans hκ)
  have hN : 0 < C.lacingNumber * κ := Nat.mul_pos hC.lacingNumber_pos hκ0
  have hDn : 0 < C.index.natAbs := Int.natAbs_pos.mpr hD.ne'
  have hn : ((C.lacingNumber * κ : ℕ) : ℤ) * C.index ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr hN.ne') hD.ne'
  have hord : orderOf s = 2 * (C.lacingNumber * κ) * C.index.natAbs := by
    rw [orderOf_eq_of_coe_eq_exp hn (by rw [hs]; push_cast; rfl), Int.natAbs_mul,
      Int.natAbs_natCast, mul_assoc 2]
  refine ⟨hord, ?_⟩
  have hpow : (s ^ C.index) ^ 2 = s ^ (2 * C.index.natAbs) := by
    conv_lhs => rw [← Int.natAbs_of_nonneg hD.le, zpow_natCast, ← pow_mul]
    rw [mul_comm]
  rw [hpow, orderOf_pow' s (mul_ne_zero two_ne_zero hDn.ne'), hord]
  have h2 : 2 * (C.lacingNumber * κ) * C.index.natAbs =
      C.lacingNumber * κ * (2 * C.index.natAbs) := by ring
  rw [h2, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (Nat.mul_pos two_pos hDn)]

variable {C}

/-- The number `q = s ^ D` of `Tilting.orderOf_of_eq_exp` is a root of unity. -/
theorem isOfFinOrder_zpow_index_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    IsOfFinOrder (s ^ C.index) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le (by decide) (hC.two_le_dualCoxeterNumber.trans hκ)
  refine IsOfFinOrder.zpow (orderOf_pos_iff.mp ?_)
  rw [(orderOf_of_eq_exp C hC hκ hs).1]
  exact Nat.mul_pos (Nat.mul_pos two_pos (Nat.mul_pos hC.lacingNumber_pos hκ0))
    (Int.natAbs_pos.mpr (C.index_pos hC.1).ne')

/-- The square of the number `q = s ^ D` of `Tilting.orderOf_of_eq_exp` is not `1`: its order
`d κ` is at least `2`. -/
theorem zpow_index_sq_ne_one_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    (s ^ C.index) ^ 2 ≠ 1 := by
  intro h
  have h1 := (orderOf_of_eq_exp C hC hκ hs).2
  rw [h, orderOf_one] at h1
  have h2 : 2 ≤ C.lacingNumber * κ :=
    (hC.two_le_dualCoxeterNumber.trans hκ).trans (Nat.le_mul_of_pos_left κ hC.lacingNumber_pos)
  omega

/-- The number `q = s ^ D` of `Tilting.orderOf_of_eq_exp` is not `1`. -/
theorem zpow_index_ne_one_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    s ^ C.index ≠ 1 := fun h =>
  zpow_index_sq_ne_one_of_eq_exp hC hκ hs (by rw [h, one_pow])

/-- The number `q = s ^ D` of `Tilting.orderOf_of_eq_exp` is not `-1`. -/
theorem zpow_index_ne_neg_one_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    s ^ C.index ≠ -1 := fun h =>
  zpow_index_sq_ne_one_of_eq_exp hC hκ hs (by rw [h, neg_one_sq])

variable (C) in
/-- The number `q = s ^ D` of `Tilting.orderOf_of_eq_exp` is a root of unity different from `1`
and from `-1`: the hypotheses on `q` under which the tilting modules form a ribbon category. -/
theorem pow_index_ne (hC : C.IsSimple) {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    IsOfFinOrder (s ^ C.index) ∧ s ^ C.index ≠ 1 ∧ s ^ C.index ≠ -1 :=
  ⟨isOfFinOrder_zpow_index_of_eq_exp hC hκ hs, zpow_index_ne_one_of_eq_exp hC hκ hs,
    zpow_index_ne_neg_one_of_eq_exp hC hκ hs⟩

end Tilting
