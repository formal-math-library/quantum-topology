/-
Orders of elements of PGL(2, K).
-/
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module

/-!
# Orders of elements of `PGL(2, K)`

An element of `GL(2, K)` with two distinct eigenvalues `ν₁`, `ν₂` has in `PGL(2, K)` the order of
`ν₁ / ν₂`, and one with the double eigenvalue `1` has infinite order in characteristic zero
unless it is trivial.

## Main definitions

* `NormalSurfaces.SeifertClass.upper`: the class of `!![l, u; 0, 1]`.
* `NormalSurfaces.SeifertClass.lower`: the class of `!![l, 0; s, 1]`.

## Main results

* `NormalSurfaces.SeifertClass.orderOf_mk_eq`: the order from two distinct eigenvalues.
* `NormalSurfaces.SeifertClass.not_isOfFinOrder_mk`: unipotent elements.
-/

open Matrix
open scoped MatrixGroups commutatorElement

namespace NormalSurfaces.SeifertClass

variable {K : Type*} [Field K]

/-- The Cayley-Hamilton formula for a power of a matrix with eigenvalues `ν₁` and `ν₂`. -/
theorem sub_smul_pow {M : Matrix (Fin 2) (Fin 2) K} {ν₁ ν₂ : K} (ht : M.trace = ν₁ + ν₂)
    (hd : M.det = ν₁ * ν₂) (k : ℕ) :
    (ν₁ - ν₂) • M ^ k = (ν₁ ^ k - ν₂ ^ k) • M +
      (ν₁ * ν₂ ^ k - ν₁ ^ k * ν₂) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hsq : M * M = (ν₁ + ν₂) • M - (ν₁ * ν₂) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [← ht, ← hd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← smul_mul_assoc, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hsq]
    module

/-- Powers that are scalar: the eigenvalues agree. -/
theorem pow_mem_range_scalar_iff {M : Matrix (Fin 2) (Fin 2) K} {ν₁ ν₂ : K}
    (ht : M.trace = ν₁ + ν₂) (hd : M.det = ν₁ * ν₂) (hne : ν₁ ≠ ν₂) (k : ℕ) :
    M ^ k ∈ Set.range (scalar (Fin 2)) ↔ ν₁ ^ k = ν₂ ^ k := by
  have hsc : ∀ a : K, scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) K) := fun a => by
    rw [scalar_apply, ← smul_one_eq_diagonal]
  have hsub : ν₁ - ν₂ ≠ 0 := sub_ne_zero.2 hne
  constructor
  · rintro ⟨c, hc⟩
    rw [hsc] at hc
    by_contra hk
    have h := sub_smul_pow ht hd k
    rw [← hc, smul_smul, ← sub_eq_iff_eq_add, ← sub_smul] at h
    have hM : M = ((ν₁ ^ k - ν₂ ^ k)⁻¹ * ((ν₁ - ν₂) * c - (ν₁ * ν₂ ^ k - ν₁ ^ k * ν₂))) •
        (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [mul_smul, h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hk), one_smul]
    generalize ((ν₁ ^ k - ν₂ ^ k)⁻¹ * ((ν₁ - ν₂) * c - (ν₁ * ν₂ ^ k - ν₁ ^ k * ν₂))) = a at hM
    subst hM
    rw [trace_smul, trace_one] at ht
    rw [det_smul, det_one, Fintype.card_fin, mul_one] at hd
    simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul] at ht
    exact hsub (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination (-(ν₁ + ν₂) - a * 2) * ht +
      4 * hd))
  · intro hk
    refine ⟨ν₁ ^ k, ?_⟩
    rw [hsc]
    refine smul_right_injective _ hsub ?_
    simp only [smul_smul]
    rw [sub_smul_pow ht hd k, hk, sub_self, zero_smul, zero_add]
    congr 1
    ring

/-- The class of a power is trivial exactly if the power is scalar. -/
theorem mk_pow_eq_one_iff (g : GL (Fin 2) K) (k : ℕ) :
    ProjGenLinGroup.mk g ^ k = 1 ↔
      (g : Matrix (Fin 2) (Fin 2) K) ^ k ∈ Set.range (scalar (Fin 2)) := by
  rw [← map_pow, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, Units.val_pow_eq_pow_val]

/-- An element with two distinct eigenvalues has the order of their ratio. -/
theorem orderOf_mk_eq (g : GL (Fin 2) K) {ν₁ ν₂ : K}
    (ht : (g : Matrix (Fin 2) (Fin 2) K).trace = ν₁ + ν₂)
    (hd : (g : Matrix (Fin 2) (Fin 2) K).det = ν₁ * ν₂) (hne : ν₁ ≠ ν₂) :
    orderOf (ProjGenLinGroup.mk g) = orderOf (ν₁ / ν₂) := by
  have h2 : ν₂ ≠ 0 := fun h => g.det_ne_zero (by rw [hd, h, mul_zero])
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [mk_pow_eq_one_iff, pow_mem_range_scalar_iff ht hd hne, div_pow,
    div_eq_one_iff_eq (pow_ne_zero _ h2)]

/-- A non-trivial unipotent element has infinite order in characteristic zero. -/
theorem not_isOfFinOrder_mk [CharZero K] (g : GL (Fin 2) K)
    (ht : (g : Matrix (Fin 2) (Fin 2) K).trace = 2)
    (hd : (g : Matrix (Fin 2) (Fin 2) K).det = 1) (hne : g ≠ 1) :
    ¬IsOfFinOrder (ProjGenLinGroup.mk g) := by
  set N : Matrix (Fin 2) (Fin 2) K := (g : Matrix (Fin 2) (Fin 2) K) - 1 with hN
  have htN : N.trace = 0 := by
    rw [hN, trace_sub, ht, trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_self]
  have hdN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    rw [det_fin_two] at hd
    rw [trace_fin_two] at ht
    simp only [hN, Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, one_ne_zero, sub_zero]
    linear_combination hd - ht
  have hNN : N * N = 0 := by
    rw [trace_fin_two] at htN
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination N 0 0 * htN - hdN
    · linear_combination N 0 1 * htN
    · linear_combination N 1 0 * htN
    · linear_combination N 1 1 * htN - hdN
  have hpow : ∀ k : ℕ, (g : Matrix (Fin 2) (Fin 2) K) ^ k = 1 + (k : K) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, show (g : Matrix (Fin 2) (Fin 2) K) = 1 + N by rw [hN]; abel, mul_add,
        mul_one, add_mul, one_mul, smul_mul_assoc, hNN, smul_zero, add_zero, Nat.cast_succ,
        add_smul, one_smul, add_assoc]
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, hk1⟩
  obtain ⟨c, hc⟩ := (mk_pow_eq_one_iff g k).1 hk1
  rw [hpow] at hc
  have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have e01 : N 0 1 = 0 := by
    have := congr_fun (congr_fun hc 0) 1
    simpa [scalar_apply, hk0, eq_comm] using this
  have e10 : N 1 0 = 0 := by
    have := congr_fun (congr_fun hc 1) 0
    simpa [scalar_apply, hk0, eq_comm] using this
  rw [trace_fin_two] at htN
  have e00 : N 0 0 = 0 := by
    refine eq_zero_of_pow_eq_zero (n := 2) ?_
    linear_combination N 0 0 * htN - hdN - N 1 0 * e01
  refine hne (Units.ext (sub_eq_zero.1 (?_ : N = 0)))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10]
  linear_combination htN - e00

/-- The class of `!![l, u; 0, 1]`. -/
def upper (l : Kˣ) (u : K) : PGL(2, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![(l : K), u; 0, 1]
    (by simp [det_fin_two]))

/-- The class of `!![l, 0; s, 1]`. -/
def lower (l : Kˣ) (s : K) : PGL(2, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![(l : K), 0; s, 1]
    (by simp [det_fin_two]))

/-- Composition of classes of affine maps. -/
theorem upper_mul (l l' : Kˣ) (u u' : K) :
    upper l u * upper l' u' = upper (l * l') ((l : K) * u' + u) := by
  rw [upper, upper, upper, ← map_mul]
  congr 1
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity. -/
theorem upper_one : upper (1 : Kˣ) (0 : K) = 1 := by
  rw [upper, ← map_one (ProjGenLinGroup.mk (n := Fin 2) (R := K))]
  congr 1
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The diagonal classes form a homomorphism. -/
theorem prod_ofFn_upper {n : ℕ} (l : Fin n → Kˣ) :
    (List.ofFn fun i => upper (l i) (0 : K)).prod = upper (∏ i, l i) 0 := by
  induction n with
  | zero => simp [upper_one]
  | succ n ih => simp [List.ofFn_succ, ih, upper_mul, Fin.prod_univ_succ]

/-- An affine map that is not a translation has the order of its linear part. -/
theorem orderOf_upper {l : Kˣ} (hl : l ≠ 1) (u : K) : orderOf (upper l u) = orderOf l := by
  rw [upper, orderOf_mk_eq _ (ν₁ := (l : K)) (ν₂ := 1) (by simp [trace_fin_two])
    (by simp [det_fin_two]) (by simpa using hl), div_one, orderOf_units]

/-- The same for a lower triangular class. -/
theorem orderOf_lower {l : Kˣ} (hl : l ≠ 1) (s : K) : orderOf (lower l s) = orderOf l := by
  rw [lower, orderOf_mk_eq _ (ν₁ := (l : K)) (ν₂ := 1) (by simp [trace_fin_two])
    (by simp [det_fin_two]) (by simpa using hl), div_one, orderOf_units]

/-- A diagonal class has the order of its ratio. -/
theorem orderOf_upper_zero (l : Kˣ) : orderOf (upper l (0 : K)) = orderOf l := by
  obtain rfl | hl := eq_or_ne l 1
  · rw [upper_one, orderOf_one, orderOf_one]
  · exact orderOf_upper hl 0

/-- A non-trivial translation has infinite order in characteristic zero. -/
theorem not_isOfFinOrder_upper [CharZero K] {u : K} (hu : u ≠ 0) :
    ¬IsOfFinOrder (upper 1 u) := by
  refine not_isOfFinOrder_mk _ (by simp [trace_fin_two]; norm_num) (by simp [det_fin_two])
    fun h => hu ?_
  simpa using congrArg (fun g : GL (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K) 0 1) h

/-- Two affine maps that do not commute have a commutator of infinite order in characteristic
zero. -/
theorem not_isOfFinOrder_commutator_upper [CharZero K] (l l' : Kˣ) {u u' : K}
    (h : (l : K) * u' + u ≠ (l' : K) * u + u') :
    ¬IsOfFinOrder ⁅upper l u, upper l' u'⁆ := by
  have key : ⁅upper l u, upper l' u'⁆ =
      upper 1 (((l : K) * u' + u) - ((l' : K) * u + u')) := by
    have h1 : upper l u * upper l' u' =
        upper 1 (((l : K) * u' + u) - ((l' : K) * u + u')) * (upper l' u' * upper l u) := by
      rw [upper_mul, upper_mul, upper_mul, one_mul, mul_comm l' l, Units.val_one, one_mul]
      congr 1
      ring
    rw [commutatorElement_def, h1]
    group
  rw [key]
  exact not_isOfFinOrder_upper (sub_ne_zero.2 h)

end NormalSurfaces.SeifertClass
