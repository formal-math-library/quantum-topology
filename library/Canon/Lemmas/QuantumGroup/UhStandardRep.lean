/-
The standard representations of the h-adic quantum group of rank one.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.HadicPBW.LatticeRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.UhUniversalRMatrix

/-!
# The representations `V_n` of `U_h` in rank one

For a Cartan datum of rank one, a field `k` of characteristic zero, a series `t` with non-zero
constant coefficient and a natural number `n`, the matrices over `k⟦X⟧` of size `n + 1` with

* `E e_b = [n - b + 1] e_{b - 1}`, `F e_b = [b + 1] e_{b + 1}`, `H e_b = (n - 2 b) e_b`,

where `[m]` is the balanced quantum integer at `q_i = e^{d_i t h}`, satisfy the defining
relations of `QuantumGroup.UhB k C t`.  This gives the representation `V_n` of rank `n + 1`, in
which the first basis vector `e_0` is a highest weight vector of weight `n`.

## Main statements

* `QuantumGroup.UhB.stdRep`: the representation by matrices, with its values on `E`, `F`, `H`,
  `K` and `K⁻¹`.
* `QuantumGroup.UhB.stdEnd`: the same representation by endomorphisms of `Fin (n + 1) → k⟦X⟧`.
* `QuantumGroup.UhB.stdEnd_E_stdVec_succ`, `QuantumGroup.UhB.stdEnd_F_stdVec`,
  `QuantumGroup.UhB.stdEnd_H_stdVec`, `QuantumGroup.UhB.stdEnd_K_stdVec`: the action on the
  basis vectors `QuantumGroup.UhB.stdVec`.
* `QuantumGroup.UhB.stdEnd_F_pow_stdVec_zero`: `F^m e_0 = [m]! e_m`, and
  `QuantumGroup.UhB.stdEnd_dividedPower_F_stdVec_zero`: `F^(m) e_0 = e_m`.
* `QuantumGroup.UhB.q_zpow_sub_one_ne_zero`: no non-zero power of `q` is `1`.
* `QuantumGroup.UhB.constantCoeff_halfParameter_ne_zero`: the parameter `1/2`, at which
  `q = e^{h/2}`, has non-zero constant coefficient, so that the representations exist there.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Matrices

variable (k : Type*) [Field k] [CharZero k] {I : Type*} (C : CartanDatum I) (t : k⟦X⟧) (n : ℕ)

/-- The matrix of `E_i` in the representation of rank `n + 1`: `E e_b = [n - b + 1] e_{b - 1}`. -/
noncomputable def stdE (i : I) : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
  Matrix.of fun a b => if (a : ℕ) + 1 = b then qInt (q k t ^ C.d i) ((n : ℤ) - (a : ℕ)) else 0

/-- The matrix of `F_i` in the representation of rank `n + 1`: `F e_b = [b + 1] e_{b + 1}`. -/
noncomputable def stdF (i : I) : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
  Matrix.of fun a b => if (a : ℕ) = b + 1 then qInt (q k t ^ C.d i) ((a : ℕ) : ℤ) else 0

/-- The matrix of `H` in the representation of rank `n + 1`: `H e_b = (n - 2 b) e_b`. -/
noncomputable def stdH : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
  Matrix.diagonal fun a => (PowerSeries.C ((((n : ℤ) - 2 * (a : ℕ) : ℤ) : k)) : k⟦X⟧)

variable {k n}

theorem stdE_apply (i : I) (a b : Fin (n + 1)) :
    stdE k C t n i a b =
      if (a : ℕ) + 1 = b then qInt (q k t ^ C.d i) ((n : ℤ) - (a : ℕ)) else 0 :=
  rfl

theorem stdF_apply (i : I) (a b : Fin (n + 1)) :
    stdF k C t n i a b = if (a : ℕ) = b + 1 then qInt (q k t ^ C.d i) ((a : ℕ) : ℤ) else 0 :=
  rfl

/-- The product `E F` is diagonal with entries `[n - a] [a + 1]`. -/
theorem stdE_mul_stdF_apply (i : I) (a b : Fin (n + 1)) :
    (stdE k C t n i * stdF k C t n i) a b =
      if a = b then qInt (q k t ^ C.d i) ((n : ℤ) - (a : ℕ)) *
        qInt (q k t ^ C.d i) ((a : ℕ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases ha : (a : ℕ) + 1 < n + 1
    · rw [Finset.sum_eq_single (⟨(a : ℕ) + 1, ha⟩ : Fin (n + 1))]
      · rw [stdE_apply, stdF_apply, if_pos rfl, if_pos rfl]
        push_cast
        rfl
      · intro c _ hc
        rw [stdE_apply, if_neg, zero_mul]
        intro h
        exact hc (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have han : (a : ℕ) = n := by have := a.isLt; omega
      rw [han, sub_self, qInt_zero, zero_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [stdE_apply, if_neg, zero_mul]
      have := c.isLt
      omega
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [stdE_apply, stdF_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) hab
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- The product `F E` is diagonal with entries `[a] [n - a + 1]`. -/
theorem stdF_mul_stdE_apply (i : I) (a b : Fin (n + 1)) :
    (stdF k C t n i * stdE k C t n i) a b =
      if a = b then qInt (q k t ^ C.d i) ((a : ℕ) : ℤ) *
        qInt (q k t ^ C.d i) ((n : ℤ) - (a : ℕ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    by_cases ha : (a : ℕ) = 0
    · rw [ha, Nat.cast_zero, qInt_zero, zero_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [stdF_apply, if_neg (by omega), zero_mul]
    · have hlt : (a : ℕ) - 1 < n + 1 := by have := a.isLt; omega
      rw [Finset.sum_eq_single (⟨(a : ℕ) - 1, hlt⟩ : Fin (n + 1))]
      · rw [stdF_apply, stdE_apply, if_pos (by simp; omega), if_pos (by simp; omega)]
        congr 2
        simp only
        have : (((a : ℕ) - 1 : ℕ) : ℤ) = (a : ℕ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          rfl
        rw [this]
        ring
      · intro c _ hc
        rw [stdF_apply, if_neg, zero_mul]
        intro h
        exact hc (Fin.ext (by simp; omega))
      · intro h
        exact absurd (Finset.mem_univ _) h
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [stdF_apply, stdE_apply]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) hab
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

end Matrices

section Relations

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [Subsingleton I] (C : CartanDatum I)
  (t : k⟦X⟧) (n : ℕ)

omit [Subsingleton I] in
/-- For `t` with non-zero constant coefficient, `q_i = e^{d_i t h}` is not its own inverse. -/
theorem q_nsmul_sub_inv_ne_zero (ht : constantCoeff t ≠ 0) (i : I) :
    ((q k (C.d i • t) : (k⟦X⟧)ˣ) : k⟦X⟧) - (((q k (C.d i • t))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [map_sub, ← q_neg_eq, q_coeff_one, q_coeff_one, map_zero, map_neg, sub_neg_eq_add,
    map_nsmul, nsmul_eq_mul] at h1
  have hd : ((C.d i : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h2 : (C.d i : k) * constantCoeff t = 0 := by
    have h3 : (2 : k) * ((C.d i : k) * constantCoeff t) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  exact ht ((mul_eq_zero.1 h2).resolve_left hd)

/-- The matrices of the representation of rank `n + 1` satisfy the defining relations of `U_h`
for a Cartan datum of rank one. -/
theorem std_relations (ht : constantCoeff t ≠ 0) :
    ∀ r ∈ relators k t C,
      preEval k (stdE k C t n) (stdF k C t n) (fun _ : I => stdH k n) r = 0 := by
  refine preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun i j => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  · rw [Subsingleton.elim i j, C.cartan_diag]
    ext a b : 1
    rw [Matrix.sub_apply, stdH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      stdE_apply]
    split_ifs with h
    · have hb : ((b : ℕ) : ℤ) = (a : ℕ) + 1 := by exact_mod_cast h.symm
      rw [hb, zsmul_eq_mul]
      push_cast
      simp only [map_sub, map_mul, map_add, map_one, map_natCast, map_ofNat]
      ring
    · simp
  · rw [Subsingleton.elim i j, C.cartan_diag]
    ext a b : 1
    rw [Matrix.sub_apply, stdH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
      Matrix.smul_apply, stdF_apply]
    split_ifs with h
    · have ha : ((a : ℕ) : ℤ) = (b : ℕ) + 1 := by exact_mod_cast h
      rw [ha, zsmul_eq_mul]
      push_cast
      simp only [map_sub, map_mul, map_add, map_one, map_natCast, map_ofNat]
      ring
    · simp
  · rw [stdH, cartanEval_diagonal]
    ext a b : 1
    rw [Matrix.sub_apply, stdE_mul_stdF_apply, stdF_mul_stdE_apply, Matrix.diagonal_apply]
    split_ifs with h
    · rw [map_eval_intCast_cartanSeries k (C.d i • t) (q_nsmul_sub_inv_ne_zero k C t ht i),
        q_nsmul_eq]
      have h1 := qInt_mul_qInt_sub_cyclic (q k t ^ C.d i) ((n : ℤ) - (a : ℕ)) ((a : ℕ) : ℤ) (-1)
      rw [qInt_neg_one] at h1
      have e1 : ((a : ℕ) : ℤ) - -1 = (a : ℕ) + 1 := by ring
      have e2 : (-1 : ℤ) - ((n : ℤ) - (a : ℕ)) = -((n : ℤ) - (a : ℕ) + 1) := by ring
      have e3 : (n : ℤ) - (a : ℕ) - (a : ℕ) = (n : ℤ) - 2 * (a : ℕ) := by ring
      rw [e1, e2, e3, qInt_neg] at h1
      linear_combination h1
    · rw [sub_zero]

/-- The representation `V_n` of `U_h` for a Cartan datum of rank one, by matrices of size
`n + 1` over `k⟦X⟧`: `E e_b = [n - b + 1] e_{b - 1}`, `F e_b = [b + 1] e_{b + 1}`,
`H e_b = (n - 2 b) e_b`. -/
noncomputable def stdRep (ht : constantCoeff t ≠ 0) :
    UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
  lift k C t _ _ _ (std_relations k C t n ht)

variable {k} {t} {n}

theorem stdRep_E (ht : constantCoeff t ≠ 0) (i : I) :
    stdRep k C t n ht (E k C t i) = stdE k C t n i :=
  lift_E _ _ _ _ i

theorem stdRep_F (ht : constantCoeff t ≠ 0) (i : I) :
    stdRep k C t n ht (F k C t i) = stdF k C t n i :=
  lift_F _ _ _ _ i

theorem stdRep_H (ht : constantCoeff t ≠ 0) (i : I) :
    stdRep k C t n ht (H k C t i) = stdH k n :=
  lift_H _ _ _ _ i

/-- In the representation of rank `n + 1` the element `K` is diagonal with entries
`q_i^(n - 2 a)`, and `K⁻¹` is diagonal with the inverse entries. -/
theorem stdRep_K (ht : constantCoeff t ≠ 0) (i : I) :
    stdRep k C t n ht (K k C t i : UhB k C t) =
        Matrix.diagonal (fun a : Fin (n + 1) =>
          (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * (a : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) ∧
      stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        Matrix.diagonal (fun a : Fin (n + 1) =>
          (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
  have hK : stdRep k C t n ht (K k C t i : UhB k C t) =
      Matrix.diagonal (fun a : Fin (n + 1) =>
        (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * (a : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
    rw [K_eq_cartanEval, map_cartanEval, stdRep_H, stdH, cartanEval_diagonal]
    congr 1
    funext a
    rw [map_eval_exp_subst_cartanArg, q_pow_zpow_val]
  refine ⟨hK, ?_⟩
  have h1 : stdRep k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
      stdRep k C t n ht (K k C t i : UhB k C t) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : Matrix.diagonal (fun a : Fin (n + 1) =>
        (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * (a : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧)) *
      Matrix.diagonal (fun a : Fin (n + 1) =>
        (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact val_zpow_mul_neg _ _
  rw [← one_mul (Matrix.diagonal fun a : Fin (n + 1) =>
    (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * (a : ℕ))) : (k⟦X⟧)ˣ) : k⟦X⟧)), ← h1, mul_assoc, hK, h2,
    mul_one]

end Relations

section Action

variable (k : Type*) [Field k] [CharZero k] {I : Type*} [Subsingleton I] (C : CartanDatum I)
  (t : k⟦X⟧) (n : ℕ)

/-- The `j`-th vector `e_j` of the standard basis of `Fin (n + 1) → k⟦X⟧`, for every natural
number `j`; it is zero for `j > n`. -/
noncomputable def stdVec (j : ℕ) : Fin (n + 1) → k⟦X⟧ :=
  fun a => if (a : ℕ) = j then 1 else 0

variable {k n}

omit [CharZero k] in
theorem stdVec_of_lt {j : ℕ} (h : j < n + 1) : stdVec k n j = Pi.single (⟨j, h⟩ : Fin (n + 1)) 1 := by
  funext a
  rw [stdVec, Pi.single_apply]
  exact if_congr ⟨fun h1 => Fin.ext h1, fun h1 => congrArg Fin.val h1⟩ rfl rfl

omit [CharZero k] in
theorem stdVec_of_gt {j : ℕ} (h : n < j) : stdVec k n j = 0 := by
  funext a
  rw [stdVec, if_neg, Pi.zero_apply]
  have := a.isLt
  omega

omit [CharZero k] in
theorem stdVec_apply_self {j : ℕ} (h : j < n + 1) : stdVec k n j ⟨j, h⟩ = 1 :=
  if_pos rfl

omit [CharZero k] in
/-- A matrix applied to `e_j` is its `j`-th column, and zero for `j > n`. -/
theorem mulVec_stdVec (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧) (j : ℕ) (a : Fin (n + 1)) :
    (M.mulVec (stdVec k n j)) a = if h : j < n + 1 then M a ⟨j, h⟩ else 0 := by
  split_ifs with h
  · rw [stdVec_of_lt h, Matrix.mulVec_single_one]
    rfl
  · rw [stdVec_of_gt (by omega), Matrix.mulVec_zero]
    rfl

variable (k n)

/-- The representation `V_n` of `U_h` for a Cartan datum of rank one, by endomorphisms of the
free module `Fin (n + 1) → k⟦X⟧`. -/
noncomputable def stdEnd (ht : constantCoeff t ≠ 0) :
    UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Fin (n + 1) → k⟦X⟧) :=
  (Matrix.toLinAlgEquiv' :
    Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ ≃ₐ[k⟦X⟧] _).toAlgHom.comp (stdRep k C t n ht)

variable {k} {t} {n}

theorem stdEnd_apply (ht : constantCoeff t ≠ 0) (x : UhB k C t) (w : Fin (n + 1) → k⟦X⟧) :
    stdEnd k C t n ht x w = (stdRep k C t n ht x).mulVec w :=
  rfl

/-- `F e_j = [j + 1] e_{j + 1}`. -/
theorem stdEnd_F_stdVec (ht : constantCoeff t ≠ 0) (i : I) (j : ℕ) :
    stdEnd k C t n ht (F k C t i) (stdVec k n j) =
      qInt (q k t ^ C.d i) ((j : ℤ) + 1) • stdVec k n (j + 1) := by
  funext a
  rw [stdEnd_apply, stdRep_F, mulVec_stdVec, Pi.smul_apply, smul_eq_mul, stdVec]
  split_ifs with h1 h2 h2
  · rw [stdF_apply, if_pos h2, h2, mul_one]
    push_cast
    rfl
  · rw [stdF_apply, if_neg h2, mul_zero]
  · have := a.isLt
    omega
  · rw [mul_zero]

/-- `E e_{j + 1} = [n - j] e_j`. -/
theorem stdEnd_E_stdVec_succ (ht : constantCoeff t ≠ 0) (i : I) (j : ℕ) :
    stdEnd k C t n ht (E k C t i) (stdVec k n (j + 1)) =
      qInt (q k t ^ C.d i) ((n : ℤ) - j) • stdVec k n j := by
  funext a
  rw [stdEnd_apply, stdRep_E, mulVec_stdVec, Pi.smul_apply, smul_eq_mul, stdVec]
  split_ifs with h1 h2 h2
  · rw [stdE_apply, if_pos (by simp [h2]), h2, mul_one]
  · rw [stdE_apply, if_neg (by simp; omega), mul_zero]
  · have hj : j = n := by have := a.isLt; omega
    rw [hj, sub_self, qInt_zero, zero_mul]
  · rw [mul_zero]

/-- `E e_0 = 0`. -/
theorem stdEnd_E_stdVec_zero (ht : constantCoeff t ≠ 0) (i : I) :
    stdEnd k C t n ht (E k C t i) (stdVec k n 0) = 0 := by
  funext a
  rw [stdEnd_apply, stdRep_E, mulVec_stdVec, dif_pos (Nat.succ_pos n), stdE_apply, if_neg]
  · rfl
  · simp

/-- `H e_j = (n - 2 j) e_j`. -/
theorem stdEnd_H_stdVec (ht : constantCoeff t ≠ 0) (i : I) (j : ℕ) :
    stdEnd k C t n ht (H k C t i) (stdVec k n j) =
      (((n : ℤ) - 2 * j : ℤ) : k⟦X⟧) • stdVec k n j := by
  funext a
  rw [stdEnd_apply, stdRep_H, mulVec_stdVec, Pi.smul_apply, smul_eq_mul, stdVec]
  split_ifs with h1 h2 h2
  · rw [stdH, Matrix.diagonal_apply, if_pos (Fin.ext h2), mul_one, map_intCast, h2]
  · rw [stdH, Matrix.diagonal_apply, if_neg (fun h => h2 (congrArg Fin.val h)), mul_zero]
  · have := a.isLt
    omega
  · rw [mul_zero]

/-- `K e_j = q_i^(n - 2 j) e_j` and `K⁻¹ e_j = q_i^(2 j - n) e_j`. -/
theorem stdEnd_K_stdVec (ht : constantCoeff t ≠ 0) (i : I) (j : ℕ) :
    stdEnd k C t n ht (K k C t i : UhB k C t) (stdVec k n j) =
        (((q k t ^ C.d i) ^ ((n : ℤ) - 2 * j) : (k⟦X⟧)ˣ) : k⟦X⟧) • stdVec k n j ∧
      stdEnd k C t n ht (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (stdVec k n j) =
        (((q k t ^ C.d i) ^ (-((n : ℤ) - 2 * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) • stdVec k n j := by
  constructor
  · funext a
    rw [stdEnd_apply, (stdRep_K C ht i).1, mulVec_stdVec, Pi.smul_apply, smul_eq_mul, stdVec]
    split_ifs with h1 h2 h2
    · rw [Matrix.diagonal_apply, if_pos (Fin.ext h2), mul_one, h2]
    · rw [Matrix.diagonal_apply, if_neg (fun h => h2 (congrArg Fin.val h)), mul_zero]
    · have := a.isLt
      omega
    · rw [mul_zero]
  · funext a
    rw [stdEnd_apply, (stdRep_K C ht i).2, mulVec_stdVec, Pi.smul_apply, smul_eq_mul, stdVec]
    split_ifs with h1 h2 h2
    · rw [Matrix.diagonal_apply, if_pos (Fin.ext h2), mul_one, h2]
    · rw [Matrix.diagonal_apply, if_neg (fun h => h2 (congrArg Fin.val h)), mul_zero]
    · have := a.isLt
      omega
    · rw [mul_zero]

/-- `F^m e_0 = [m]! e_m`. -/
theorem stdEnd_F_pow_stdVec_zero (ht : constantCoeff t ≠ 0) (i : I) (m : ℕ) :
    stdEnd k C t n ht (F k C t i ^ m) (stdVec k n 0) =
      qFactorial (q k t ^ C.d i) m • stdVec k n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, stdEnd_F_stdVec, smul_smul,
      qFactorial_succ]

/-- `K^m e_j = q_i^(m (n - 2 j)) e_j`. -/
theorem stdEnd_K_pow_stdVec (ht : constantCoeff t ≠ 0) (i : I) (j m : ℕ) :
    stdEnd k C t n ht ((K k C t i : UhB k C t) ^ m) (stdVec k n j) =
      (((q k t ^ C.d i) ^ ((m : ℤ) * ((n : ℤ) - 2 * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) • stdVec k n j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, (stdEnd_K_stdVec C ht i j).1,
      smul_smul, val_zpow_mul_val_zpow]
    push_cast
    ring

/-- `F^(m) e_0 = e_m` for the quantum divided powers at `q_i`. -/
theorem stdEnd_dividedPower_F_stdVec_zero (ht : constantCoeff t ≠ 0) (i : I) (m : ℕ) :
    stdEnd k C t n ht (dividedPowerB (q k t ^ C.d i) (F k C t i) m) (stdVec k n 0) =
      stdVec k n m := by
  rw [dividedPowerB, map_smul, LinearMap.smul_apply, stdEnd_F_pow_stdVec_zero, smul_smul,
    Ring.inverse_mul_cancel _ (isUnit_qFactorial_q_pow k t (C.d i) m), one_smul]

end Action

section Parameter

variable {k : Type*} [Field k] [CharZero k]

/-- For `t` with non-zero constant coefficient, no non-zero power of `q = e^{t h}` is `1`. -/
theorem q_zpow_sub_one_ne_zero {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {a : ℤ} (ha : a ≠ 0) :
    ((q k t ^ a : (k⟦X⟧)ˣ) : k⟦X⟧) - 1 ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [map_sub, coeff_one_q_zpow, coeff_one, if_neg one_ne_zero, sub_zero, map_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ha (by exact_mod_cast h2)
  · exact ht h2

end Parameter

section Half

variable (k : Type*) [Field k] [CharZero k]

/-- The parameter `1/2` has non-zero constant coefficient. -/
theorem constantCoeff_halfParameter_ne_zero : constantCoeff (halfParameter k) ≠ 0 := by
  rw [halfParameter, constantCoeff_C]
  simp

/-- The symmetrizer of type `A₁` is `1`, so that `q_0 = q` there. -/
theorem q_pow_d_typeA_one :
    q k (halfParameter k) ^ (CartanDatum.typeA 1).d 0 = q k (halfParameter k) :=
  pow_one _

end Half

end UhB

end QuantumGroup
