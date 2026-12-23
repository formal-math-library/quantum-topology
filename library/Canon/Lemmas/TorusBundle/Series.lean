import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Modular
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# A series of locally conjugate hyperbolic matrices

The symmetric matrices `seriesA = (1 21; 21 442)` and `seriesB = (106 189; 189 337)` of trace
`443` are conjugate modulo every positive integer, as are then all their powers, but no positive
power of the one is conjugate in `GL(2, ℤ)` to that power of the other or to its inverse.

The matrices `T` with `T seriesA = seriesB T` form a lattice on which the determinant is the
form `9 x² + 11 x z - 9 z²`.  It represents `9` and `35²`, so squares prime to any given prime,
but it represents neither `1` nor `-1`, by descent with its automorph.
-/

open Matrix
open scoped MatrixGroups

namespace TorusBundle

/-- The first matrix of the series, `(1 21; 21 442)`. -/
def seriesA : SL(2, ℤ) := ⟨!![1, 21; 21, 442], by norm_num [det_fin_two_of]⟩

/-- The second matrix of the series, `(106 189; 189 337)`. -/
def seriesB : SL(2, ℤ) := ⟨!![106, 189; 189, 337], by norm_num [det_fin_two_of]⟩

/-- The general integral solution of `T seriesA = seriesB T`. -/
def intertwiner (x z : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![x, 5 * x + 9 * z; z, 9 * x + 16 * z]

/-- The determinant of an intertwiner. -/
theorem det_intertwiner (x z : ℤ) :
    (intertwiner x z).det = 9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 := by
  rw [intertwiner, det_fin_two_of]
  ring

/-- An intertwiner intertwines the two matrices. -/
theorem intertwiner_mul (x z : ℤ) :
    intertwiner x z * (seriesA : Matrix (Fin 2) (Fin 2) ℤ) =
      (seriesB : Matrix (Fin 2) (Fin 2) ℤ) * intertwiner x z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [intertwiner, seriesA, seriesB, mul_apply, Fin.sum_univ_two] <;> ring

/-- Every integral matrix that intertwines the two matrices is an intertwiner. -/
theorem eq_intertwiner_of_mul_eq {P : Matrix (Fin 2) (Fin 2) ℤ}
    (h : P * (seriesA : Matrix (Fin 2) (Fin 2) ℤ) = (seriesB : Matrix (Fin 2) (Fin 2) ℤ) * P) :
    P = intertwiner (P 0 0) (P 1 0) := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [seriesA, seriesB, mul_apply, Fin.sum_univ_two] at h00 h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intertwiner] <;> linarith

/-- One of the two linear forms `9 x - 5 z`, `9 x + 16 z` is smaller than `z` when the form
`9 x² + 11 x z - 9 z²` has the value `1` or `-1`. -/
theorem natAbs_lt_of_norm_one {x z e : ℤ} (he : e = 1 ∨ e = -1) (hz : z ≠ 0)
    (h : 9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 = e) :
    (9 * x - 5 * z).natAbs < z.natAbs ∨ (9 * x + 16 * z).natAbs < z.natAbs := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hp : (9 * x - 5 * z) * (9 * x + 16 * z) = z ^ 2 + 9 * e := by
    linear_combination (9 : ℤ) * h
  have hz1 : 1 ≤ z ^ 2 := by
    have : 0 < z ^ 2 := by positivity
    omega
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, ← sq_le_sq] at h1 h2
  have hs : (9 * x + 16 * z - (9 * x - 5 * z)) ^ 2 = 441 * z ^ 2 := by ring
  rcases he with rfl | rfl <;>
    nlinarith [mul_le_mul h1 h2 (sq_nonneg z) (sq_nonneg (9 * x - 5 * z))]

/-- The form `9 x² + 11 x z - 9 z²` represents neither `1` nor `-1`. -/
theorem norm_ne_one (x z e : ℤ) (he : e = 1 ∨ e = -1) :
    9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 ≠ e := by
  induction hn : z.natAbs using Nat.strong_induction_on generalizing x z e with
  | _ n ih =>
    intro h
    by_cases hz : z = 0
    · subst hz
      rcases he with rfl | rfl
      · have : (3 * x) ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.1 this with h | h <;> omega
      · nlinarith [sq_nonneg x]
    have hne : -e = 1 ∨ -e = -1 := by omega
    rcases natAbs_lt_of_norm_one he hz h with h1 | h1
    · exact ih _ (hn ▸ h1) (-16 * x + 9 * z) (9 * x - 5 * z) (-e) hne rfl
        (by linear_combination (-1 : ℤ) * h)
    · exact ih _ (hn ▸ h1) (5 * x + 9 * z) (9 * x + 16 * z) (-e) hne rfl
        (by linear_combination (-1 : ℤ) * h)

/-- No unimodular integral matrix intertwines the two matrices. -/
theorem not_intertwine_of_isUnit {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : IsUnit P.det) :
    P * (seriesA : Matrix (Fin 2) (Fin 2) ℤ) ≠ (seriesB : Matrix (Fin 2) (Fin 2) ℤ) * P := by
  intro h
  rw [eq_intertwiner_of_mul_eq h, det_intertwiner] at hP
  exact norm_ne_one _ _ _ (Int.isUnit_iff.1 hP) rfl

/-- The two matrices are conjugate modulo every positive integer. -/
theorem isConj_map_series {n : ℕ} (hn : n ≠ 0) :
    IsConj (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) seriesA)
      (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) seriesB) := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  have h3 : IsCoprime (3 : ℤ) (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm
  have h35 : IsCoprime (35 : ℤ) ((3 : ℤ) ^ a) :=
    IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.2 rfl)
  obtain ⟨s, s', hs⟩ := h3
  obtain ⟨t, t', ht⟩ := h35
  have hpm : IsCoprime ((3 : ℤ) ^ a) (m : ℤ) := IsCoprime.pow_left ⟨s, s', hs⟩
  obtain ⟨c, b, hcb⟩ := hpm
  let x : ℤ := 9 * s * (c * 3 ^ a) + 170 * t * (b * m)
  let z : ℤ := -5 * s * (c * 3 ^ a) + -95 * t * (b * m)
  have hdm : (m : ℤ) ∣ 9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e1 : (c : ZMod m) * 3 ^ a = 1 := by
      simpa using congrArg (Int.cast : ℤ → ZMod m) hcb
    have e2 : (s : ZMod m) * 3 = 1 := by
      simpa using congrArg (Int.cast : ℤ → ZMod m) hs
    simp only [x, z]
    push_cast
    simp only [e1, ZMod.natCast_self, mul_zero, add_zero, mul_one]
    linear_combination ((s : ZMod m) * 3 + 1) * e2
  have hd3 : (3 : ℤ) ^ a ∣ 9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 - 1 := by
    have hc : ((3 ^ a : ℕ) : ℤ) = (3 : ℤ) ^ a := by push_cast; rfl
    rw [← hc, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e3 : ((3 : ZMod (3 ^ a)) ^ a) = 0 := by
      rw [← ZMod.natCast_self (3 ^ a)]
      push_cast
      rfl
    have e1 : (b : ZMod (3 ^ a)) * m = 1 := by
      simpa [e3] using congrArg (Int.cast : ℤ → ZMod (3 ^ a)) hcb
    have e2 : (t : ZMod (3 ^ a)) * 35 = 1 := by
      simpa [e3] using congrArg (Int.cast : ℤ → ZMod (3 ^ a)) ht
    simp only [x, z]
    push_cast
    simp only [e1, e3, mul_zero, zero_add, mul_one]
    linear_combination ((t : ZMod (3 ^ a)) * 35 + 1) * e2
  have hd : ((9 * x ^ 2 + 11 * x * z - 9 * z ^ 2 : ℤ) : ZMod (3 ^ a * m)) = 1 := by
    have h := IsCoprime.mul_dvd ⟨c, b, hcb⟩ hd3 hdm
    rw [show (3 : ℤ) ^ a * (m : ℤ) = ((3 ^ a * m : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero] at h
    exact h
  let U : SL(2, ZMod (3 ^ a * m)) :=
    ⟨(intertwiner x z).map (Int.castRingHom _), by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_intertwiner]
      exact hd⟩
  refine isConj_iff.2 ⟨U, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  exact Matrix.map_mul.symm.trans
    ((congrArg (fun N => N.map (Int.castRingHom (ZMod (3 ^ a * m)))) (intertwiner_mul x z)).trans
      Matrix.map_mul)

/-- The powers of the two matrices are conjugate modulo every positive integer. -/
theorem isConj_map_series_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    IsConj (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (seriesA ^ k))
      (SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (seriesB ^ k)) := by
  rw [map_pow, map_pow]
  exact (isConj_map_series hn).pow k

/-- The coefficients of the powers of a matrix of determinant one and trace `443`:
`u 0 = 0`, `u 1 = 1`, `u (k + 2) = 443 u (k + 1) - u k`. -/
def powerCoeff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 443 * powerCoeff (k + 1) - powerCoeff k

/-- The coefficients increase strictly from zero. -/
theorem powerCoeff_lt_succ (k : ℕ) : 0 ≤ powerCoeff k ∧ powerCoeff k < powerCoeff (k + 1) := by
  induction k with
  | zero => simp [powerCoeff]
  | succ k ih =>
    refine ⟨by omega, ?_⟩
    rw [powerCoeff]
    omega

/-- The coefficients after the first are not zero. -/
theorem powerCoeff_succ_ne_zero (k : ℕ) : powerCoeff (k + 1) ≠ 0 := by
  have := powerCoeff_lt_succ k
  omega

/-- The positive powers of a matrix of determinant one and trace `443` are combinations of the
matrix and the identity. -/
theorem coe_pow_succ_eq {M : SL(2, ℤ)} (hM : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℤ) = 443)
    (k : ℕ) : ((M ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      powerCoeff (k + 1) • (M : Matrix (Fin 2) (Fin 2) ℤ) - powerCoeff k • 1 := by
  induction k with
  | zero => simp [powerCoeff]
  | succ k ih =>
    have h2 : (M : Matrix (Fin 2) (Fin 2) ℤ) * M =
        (443 : ℤ) • (M : Matrix (Fin 2) (Fin 2) ℤ) - 1 := by
      have hd := M.det_coe
      rw [det_fin_two] at hd
      rw [trace_fin_two] at hM
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, Fin.sum_univ_two,
        one_apply]
      fin_cases i <;> fin_cases j <;> simp <;> grind
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih, sub_mul, smul_mul_assoc, smul_mul_assoc,
      one_mul, h2, smul_sub, smul_smul,
      show powerCoeff (k + 1 + 1) = 443 * powerCoeff (k + 1) - powerCoeff k from rfl, sub_smul,
      mul_comm]
    abel

/-- The trace of `seriesA` is `443`. -/
theorem trace_seriesA : Matrix.trace (seriesA : Matrix (Fin 2) (Fin 2) ℤ) = 443 := by
  simp [seriesA, trace_fin_two]

/-- The trace of `seriesB` is `443`. -/
theorem trace_seriesB : Matrix.trace (seriesB : Matrix (Fin 2) (Fin 2) ℤ) = 443 := by
  simp [seriesB, trace_fin_two]

/-- The trace of a positive power of a matrix of determinant one and trace `443`. -/
theorem trace_pow_succ {M : SL(2, ℤ)} (hM : Matrix.trace (M : Matrix (Fin 2) (Fin 2) ℤ) = 443)
    (k : ℕ) :
    Matrix.trace ((M ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      443 * powerCoeff (k + 1) - 2 * powerCoeff k := by
  rw [coe_pow_succ_eq hM, trace_sub, trace_smul, trace_smul, hM, trace_one]
  simp [mul_comm]

/-- The traces of the positive powers increase strictly. -/
theorem strictMono_trace_pow :
    StrictMono fun k : ℕ =>
      Matrix.trace ((seriesA ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := powerCoeff_lt_succ k
  have h2 := powerCoeff_lt_succ (k + 1)
  have h3 : powerCoeff (k + 1 + 1) = 443 * powerCoeff (k + 1) - powerCoeff k := rfl
  rw [trace_pow_succ trace_seriesA, trace_pow_succ trace_seriesA]
  omega

/-- The matrices of the series are hyperbolic: their traces are larger than two. -/
theorem two_lt_trace_series_pow (k : ℕ) :
    2 < Matrix.trace ((seriesA ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ∧
      2 < Matrix.trace ((seriesB ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
  have h1 := powerCoeff_lt_succ k
  rw [trace_pow_succ trace_seriesA, trace_pow_succ trace_seriesB]
  omega

/-- The rotation `S` conjugates a symmetric matrix of determinant one into its inverse. -/
theorem S_mul_mul_inv_of_transpose_eq {M : SL(2, ℤ)}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℤ)ᵀ = M) : ModularGroup.S * M * ModularGroup.S⁻¹ = M⁻¹ := by
  have h01 := congrFun (congrFun hM 0) 1
  rw [transpose_apply] at h01
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  ext i j
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    ModularGroup.coe_S, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [h01]

/-- A positive power of either matrix of the series is conjugate to its inverse by `S`. -/
theorem S_mul_series_pow_mul_inv (k : ℕ) :
    ModularGroup.S * seriesA ^ k * ModularGroup.S⁻¹ = (seriesA ^ k)⁻¹ ∧
      ModularGroup.S * seriesB ^ k * ModularGroup.S⁻¹ = (seriesB ^ k)⁻¹ := by
  constructor
  · rw [← conj_pow, S_mul_mul_inv_of_transpose_eq
      (by simp [seriesA, ← ext_iff, Fin.forall_fin_two]), inv_pow]
  · rw [← conj_pow, S_mul_mul_inv_of_transpose_eq
      (by simp [seriesB, ← ext_iff, Fin.forall_fin_two]), inv_pow]

/-- **No positive power of the first matrix is conjugate in `GL(2, ℤ)` to the same power of
the second or to its inverse.** -/
theorem series_pow_not_conj (k : ℕ) (P : GL (Fin 2) ℤ) :
    P * SpecialLinearGroup.toGL (seriesA ^ (k + 1)) * P⁻¹ ≠
        SpecialLinearGroup.toGL (seriesB ^ (k + 1)) ∧
      P * SpecialLinearGroup.toGL (seriesA ^ (k + 1)) * P⁻¹ ≠
        (SpecialLinearGroup.toGL (seriesB ^ (k + 1)))⁻¹ := by
  have key : ∀ Q : GL (Fin 2) ℤ, Q * SpecialLinearGroup.toGL (seriesA ^ (k + 1)) * Q⁻¹ ≠
      SpecialLinearGroup.toGL (seriesB ^ (k + 1)) := by
    intro Q h
    rw [mul_inv_eq_iff_eq_mul] at h
    have h' : (Q : Matrix (Fin 2) (Fin 2) ℤ) *
          ((seriesA ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        ((seriesB ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * Q := congrArg Units.val h
    rw [coe_pow_succ_eq trace_seriesA, coe_pow_succ_eq trace_seriesB, mul_sub, sub_mul,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one, one_mul,
      sub_left_inj] at h'
    exact not_intertwine_of_isUnit ((isUnit_iff_isUnit_det _).1 Q.isUnit)
      (smul_right_injective _ (powerCoeff_succ_ne_zero k) h')
  refine ⟨key P, fun h => key (SpecialLinearGroup.toGL ModularGroup.S⁻¹ * P) ?_⟩
  have hS : seriesB ^ (k + 1) = ModularGroup.S⁻¹ * (seriesB ^ (k + 1))⁻¹ * ModularGroup.S := by
    rw [← (S_mul_series_pow_mul_inv (k + 1)).2]
    group
  rw [_root_.mul_inv_rev, ← mul_assoc, mul_assoc _ P, mul_assoc _ (P * _) P⁻¹, h, ← map_inv,
    ← map_inv, inv_inv, ← map_mul, ← map_mul, ← hS]

/-- No positive power of the first matrix is conjugate in `SL(2, ℤ)` to the same power of the
second. -/
theorem series_pow_not_isConj (k : ℕ) : ¬IsConj (seriesA ^ (k + 1)) (seriesB ^ (k + 1)) := by
  rw [isConj_iff]
  rintro ⟨c, hc⟩
  exact (series_pow_not_conj k (SpecialLinearGroup.toGL c)).1 (by rw [← hc]; simp)

/-- Matrices of `SL(2, ℤ)` conjugate in `GL(2, ℤ)`, or conjugate up to inversion, have equal
traces. -/
theorem trace_eq_of_conj_or_conj_inv {A B : SL(2, ℤ)} {P : GL (Fin 2) ℤ}
    (h : P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
      P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹) :
    Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) := by
  have key : ∀ C : SL(2, ℤ), P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL C →
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.trace (C : Matrix (Fin 2) (Fin 2) ℤ) :=
    fun C hC => by
    have h' : (P : Matrix (Fin 2) (Fin 2) ℤ) * A * (P⁻¹ : GL (Fin 2) ℤ) = C :=
      congrArg Units.val hC
    rw [← h', trace_units_conj]
  rcases h with h | h
  · exact key B h
  · rw [key B⁻¹ (by rw [h, map_inv]), SpecialLinearGroup.coe_inv, adjugate_fin_two,
      trace_fin_two, trace_fin_two]
    simp [add_comm]

end TorusBundle
