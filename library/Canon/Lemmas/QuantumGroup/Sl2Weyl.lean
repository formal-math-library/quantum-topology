/-
The Weyl modules of quantum `sl₂` in the divided-power basis, as matrices over a commutative ring.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weyl modules of quantum `sl₂` as matrices

Let `v` be a unit of a commutative ring `R` and `n` a natural number.  On the free module with
basis `e_0, …, e_n` the formulas

* `K e_j = v ^ (n - 2 j) e_j`,
* `E e_j = [n - j + 1] e_(j - 1)` (and `E e_0 = 0`),
* `F e_j = [j + 1] e_(j + 1)` (and `F e_n = 0`)

define the Weyl module of highest weight `n` of quantum `sl₂` in its divided-power basis
`e_j = F ^ j e_0 / [j]!`.  All matrix entries are Laurent polynomials in `v` with integer
coefficients, so the matrices make sense over every commutative ring, and so do the divided
powers `E ^ r / [r]!`, `F ^ r / [r]!`, whose entries are Gaussian binomials.

## Main definitions

* `Sl2Weyl.K`, `Sl2Weyl.Kinv`, `Sl2Weyl.E`, `Sl2Weyl.F`: the matrices of the generators.
* `Sl2Weyl.EDiv`, `Sl2Weyl.FDiv`: the matrices of the divided powers.

## Main results

* `Sl2Weyl.K_mul_E`, `Sl2Weyl.K_mul_F`, `Sl2Weyl.commutator`: the defining relations of quantum
  `sl₂`, the last one in the division-free form `(v - v⁻¹) (E F - F E) = K - K⁻¹`.
* `Sl2Weyl.E_pow`, `Sl2Weyl.F_pow`: `E ^ r = [r]! EDiv r` and `F ^ r = [r]! FDiv r`.
* `Sl2Weyl.map_E` and its companions: compatibility with ring homomorphisms.
-/

namespace QuantumGroup

namespace Sl2Weyl

open Matrix

variable {R : Type*} [CommRing R]

/-- The matrix with entry `c i` in position `(i, i + r)` and zeros elsewhere: it sends the basis
vector `e_j` to `c (j - r) e_(j - r)`. -/
def up (n r : ℕ) (c : ℕ → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if (i : ℕ) + r = (j : ℕ) then c i else 0

/-- The matrix with entry `c i` in position `(i, i - r)` and zeros elsewhere: it sends the basis
vector `e_j` to `c (j + r) e_(j + r)`. -/
def down (n r : ℕ) (c : ℕ → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) + r then c i else 0

/-- Entries of `up`. -/
theorem up_apply (n r : ℕ) (c : ℕ → R) (i j : Fin (n + 1)) :
    up n r c i j = if (i : ℕ) + r = (j : ℕ) then c i else 0 :=
  rfl

/-- Entries of `down`. -/
theorem down_apply (n r : ℕ) (c : ℕ → R) (i j : Fin (n + 1)) :
    down n r c i j = if (i : ℕ) = (j : ℕ) + r then c i else 0 :=
  rfl

/-- A sum over `Fin (n + 1)` of terms supported at the index with value `m`. -/
theorem sum_ite_val_eq (n m : ℕ) (g : Fin (n + 1) → R) :
    (∑ k : Fin (n + 1), if m = (k : ℕ) then g k else 0) =
      if h : m < n + 1 then g ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m, h⟩ : Fin (n + 1))]
    · simp
    · intro k _ hk
      rw [if_neg]
      intro hm
      exact hk (Fin.ext hm.symm)
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro hm
    exact h (hm ▸ k.isLt)

/-- Product of two matrices of type `up`. -/
theorem up_mul_up (n r s : ℕ) (c d : ℕ → R) :
    up n r c * up n s d = up n (r + s) fun i => c i * d (i + r) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [up_apply, ite_mul, zero_mul]
  rw [sum_ite_val_eq]
  have hj := j.isLt
  by_cases h : (i : ℕ) + (r + s) = (j : ℕ)
  · have h1 : (i : ℕ) + r < n + 1 := by omega
    have h2 : (i : ℕ) + r + s = (j : ℕ) := by omega
    rw [dif_pos h1, if_pos h]
    simp only [h2, if_true]
  · rw [if_neg h]
    by_cases h1 : (i : ℕ) + r < n + 1
    · have h2 : ¬ (i : ℕ) + r + s = (j : ℕ) := by omega
      rw [dif_pos h1]
      simp only [h2, if_false, mul_zero]
    · rw [dif_neg h1]

/-- Product of two matrices of type `down`. -/
theorem down_mul_down (n r s : ℕ) (c d : ℕ → R) :
    down n r c * down n s d = down n (r + s) fun i => c i * d (i - r) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [down_apply]
  have hterm : ∀ k : Fin (n + 1),
      (if (i : ℕ) = (k : ℕ) + r then c i else 0) * (if (k : ℕ) = (j : ℕ) + s then d k else 0) =
      if (j : ℕ) + s = (k : ℕ) then
        (if (i : ℕ) = (k : ℕ) + r then c i * d k else 0) else 0 := by
    intro k
    by_cases h : (k : ℕ) = (j : ℕ) + s
    · rw [if_pos h, if_pos h.symm]
      split_ifs <;> simp
    · have h' : ¬ (j : ℕ) + s = (k : ℕ) := fun e => h e.symm
      rw [if_neg h, if_neg h', mul_zero]
  rw [Finset.sum_congr rfl fun k _ => hterm k, sum_ite_val_eq]
  have hj := j.isLt
  have hi := i.isLt
  by_cases h : (i : ℕ) = (j : ℕ) + (r + s)
  · have h1 : (j : ℕ) + s < n + 1 := by omega
    have h2 : (i : ℕ) = (j : ℕ) + s + r := by omega
    have h3 : (i : ℕ) - r = (j : ℕ) + s := by omega
    rw [dif_pos h1, if_pos h]
    simp only [h3]
    rw [if_pos h2]
  · rw [if_neg h]
    by_cases h1 : (j : ℕ) + s < n + 1
    · have h2 : ¬ (i : ℕ) = (j : ℕ) + s + r := by omega
      rw [dif_pos h1]
      simp only [h2, if_false]
    · rw [dif_neg h1]

/-- A sum over `Fin (n + 1)` of terms supported at the index `k` with `k + s = m`. -/
theorem sum_ite_val_add_eq (n m s : ℕ) (g : Fin (n + 1) → R) :
    (∑ k : Fin (n + 1), if (k : ℕ) + s = m then g k else 0) =
      if h : s ≤ m ∧ m - s < n + 1 then g ⟨m - s, h.2⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨m - s, h.2⟩ : Fin (n + 1))]
    · have : m - s + s = m := Nat.sub_add_cancel h.1
      simp [this]
    · intro k _ hk
      rw [if_neg]
      intro hm
      apply hk
      apply Fin.ext
      simp only
      omega
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro hm
    have := k.isLt
    exact h ⟨by omega, by omega⟩

/-- Scalar multiples of matrices of type `up`. -/
theorem smul_up (n r : ℕ) (a : R) (c : ℕ → R) : a • up n r c = up n r fun i => a * c i := by
  ext i j
  simp only [Matrix.smul_apply, up_apply, smul_eq_mul, mul_ite, mul_zero]

/-- Scalar multiples of matrices of type `down`. -/
theorem smul_down (n r : ℕ) (a : R) (c : ℕ → R) :
    a • down n r c = down n r fun i => a * c i := by
  ext i j
  simp only [Matrix.smul_apply, down_apply, smul_eq_mul, mul_ite, mul_zero]

/-- A matrix of type `up` with shift larger than `n` vanishes. -/
theorem up_eq_zero_of_lt {n r : ℕ} (h : n < r) (c : ℕ → R) : up n r c = 0 := by
  ext i j
  have hj := j.isLt
  rw [up_apply, if_neg (by omega)]
  rfl

/-- A matrix of type `down` with shift larger than `n` vanishes. -/
theorem down_eq_zero_of_lt {n r : ℕ} (h : n < r) (c : ℕ → R) : down n r c = 0 := by
  ext i j
  have hi := i.isLt
  rw [down_apply, if_neg (by omega)]
  rfl

section Generators

variable (v : Rˣ) (n : ℕ)

/-- The matrix of `K` on the Weyl module of highest weight `n`: diagonal, with
`K e_j = v ^ (n - 2 j) e_j`. -/
def K : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun i => ((v ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) : Rˣ) : R)

/-- The matrix of `K⁻¹` on the Weyl module of highest weight `n`: diagonal, with
`K⁻¹ e_j = v ^ (2 j - n) e_j`. -/
def Kinv : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun i => ((v ^ (2 * ((i : ℕ) : ℤ) - (n : ℤ)) : Rˣ) : R)

/-- The matrix of `E` on the Weyl module of highest weight `n`: `E e_j = [n - j + 1] e_(j - 1)`,
so the entry in position `(i, i + 1)` is `[n - i]`. -/
def E : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  up n 1 fun i => qInt v ((n - i : ℕ) : ℤ)

/-- The matrix of `F` on the Weyl module of highest weight `n`: `F e_j = [j + 1] e_(j + 1)`,
so the entry in position `(i, i - 1)` is `[i]`. -/
def F : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  down n 1 fun i => qInt v (i : ℤ)

/-- The matrix of the divided power `E ^ r / [r]!` on the Weyl module of highest weight `n`:
`e_j ↦ [n - j + r choose r] e_(j - r)`, so the entry in position `(i, i + r)` is
`[n - i choose r]`. -/
def EDiv (r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  up n r fun i => qBinomial v (n - i) r

/-- The matrix of the divided power `F ^ r / [r]!` on the Weyl module of highest weight `n`:
`e_j ↦ [j + r choose r] e_(j + r)`, so the entry in position `(i, i - r)` is `[i choose r]`. -/
def FDiv (r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  down n r fun i => qBinomial v i r

/-- Entries of `E`. -/
theorem E_apply (i j : Fin (n + 1)) :
    E v n i j = if (i : ℕ) + 1 = (j : ℕ) then qInt v ((n - (i : ℕ) : ℕ) : ℤ) else 0 :=
  rfl

/-- Entries of `F`. -/
theorem F_apply (i j : Fin (n + 1)) :
    F v n i j = if (i : ℕ) = (j : ℕ) + 1 then qInt v ((i : ℕ) : ℤ) else 0 :=
  rfl

/-- Entries of `EDiv`. -/
theorem EDiv_apply (r : ℕ) (i j : Fin (n + 1)) :
    EDiv v n r i j = if (i : ℕ) + r = (j : ℕ) then qBinomial v (n - (i : ℕ)) r else 0 :=
  rfl

/-- Entries of `FDiv`. -/
theorem FDiv_apply (r : ℕ) (i j : Fin (n + 1)) :
    FDiv v n r i j = if (i : ℕ) = (j : ℕ) + r then qBinomial v (i : ℕ) r else 0 :=
  rfl

/-- `K * K⁻¹ = 1`. -/
theorem K_mul_Kinv : K v n * Kinv v n = 1 := by
  rw [K, Kinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← val_zpow_add]
  have : (n : ℤ) - 2 * ((i : ℕ) : ℤ) + (2 * ((i : ℕ) : ℤ) - (n : ℤ)) = 0 := by ring
  rw [this, zpow_zero, Units.val_one]

/-- `K⁻¹ * K = 1`. -/
theorem Kinv_mul_K : Kinv v n * K v n = 1 := by
  rw [K, Kinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← val_zpow_add]
  have : 2 * ((i : ℕ) : ℤ) - (n : ℤ) + ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) = 0 := by ring
  rw [this, zpow_zero, Units.val_one]

/-- `K` commutes with a matrix of type `up` with shift `r` up to the factor `v ^ (2 r)`. -/
theorem K_mul_up (r : ℕ) (c : ℕ → R) :
    K v n * up n r c = ((v ^ (2 * (r : ℤ)) : Rˣ) : R) • (up n r c * K v n) := by
  ext i j
  rw [K, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, up_apply, smul_eq_mul]
  by_cases h : (i : ℕ) + r = (j : ℕ)
  · rw [if_pos h]
    have e : ((v ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ (2 * (r : ℤ)) : Rˣ) : R) * ((v ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [← val_zpow_add]
      refine val_zpow_congr v ?_
      rw [← h]
      push_cast
      ring
    rw [e]
    ring
  · rw [if_neg h]
    ring

/-- `K` commutes with a matrix of type `down` with shift `r` up to the factor `v ^ (-2 r)`. -/
theorem K_mul_down (r : ℕ) (c : ℕ → R) :
    K v n * down n r c = ((v ^ (-(2 * (r : ℤ))) : Rˣ) : R) • (down n r c * K v n) := by
  ext i j
  rw [K, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, down_apply, smul_eq_mul]
  by_cases h : (i : ℕ) = (j : ℕ) + r
  · rw [if_pos h]
    have e : ((v ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ (-(2 * (r : ℤ))) : Rˣ) : R) * ((v ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : Rˣ) : R) := by
      rw [← val_zpow_add]
      refine val_zpow_congr v ?_
      rw [h]
      push_cast
      ring
    rw [e]
    ring
  · rw [if_neg h]
    ring

/-- The relation `K E = v² E K`. -/
theorem K_mul_E : K v n * E v n = ((v ^ (2 : ℤ) : Rˣ) : R) • (E v n * K v n) := by
  rw [E, K_mul_up]
  norm_num

/-- The relation `K F = v⁻² F K`. -/
theorem K_mul_F : K v n * F v n = ((v ^ (-2 : ℤ) : Rˣ) : R) • (F v n * K v n) := by
  rw [F, K_mul_down]
  norm_num

/-- Entries of `E * F`: diagonal, with `(E F) e_i = [n - i] [i + 1] e_i`. -/
theorem E_mul_F_apply (i j : Fin (n + 1)) :
    (E v n * F v n) i j =
      if i = j then qInt v ((n - (i : ℕ) : ℕ) : ℤ) * qInt v (((i : ℕ) : ℤ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  simp only [E_apply, F_apply, ite_mul, zero_mul]
  rw [sum_ite_val_eq]
  have hi := i.isLt
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    by_cases h1 : (i : ℕ) + 1 < n + 1
    · rw [dif_pos h1]
      simp
    · rw [dif_neg h1]
      have : n - (i : ℕ) = 0 := by omega
      rw [this]
      simp
  · rw [if_neg h]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    by_cases h1 : (i : ℕ) + 1 < n + 1
    · rw [dif_pos h1]
      simp only [Nat.add_right_cancel_iff, hne, if_false, mul_zero]
    · rw [dif_neg h1]

/-- Entries of `F * E`: diagonal, with `(F E) e_i = [i] [n - i + 1] e_i`. -/
theorem F_mul_E_apply (i j : Fin (n + 1)) :
    (F v n * E v n) i j =
      if i = j then qInt v ((i : ℕ) : ℤ) * qInt v (((n - (i : ℕ) : ℕ) : ℤ) + 1) else 0 := by
  rw [Matrix.mul_apply]
  simp only [E_apply, F_apply]
  have hterm : ∀ k : Fin (n + 1),
      (if (i : ℕ) = (k : ℕ) + 1 then qInt v ((i : ℕ) : ℤ) else 0) *
        (if (k : ℕ) + 1 = (j : ℕ) then qInt v ((n - (k : ℕ) : ℕ) : ℤ) else 0) =
      if (k : ℕ) + 1 = (i : ℕ) then
        qInt v ((i : ℕ) : ℤ) *
          (if (k : ℕ) + 1 = (j : ℕ) then qInt v ((n - (k : ℕ) : ℕ) : ℤ) else 0) else 0 := by
    intro k
    by_cases h : (k : ℕ) + 1 = (i : ℕ)
    · rw [if_pos h, if_pos h.symm]
    · have h' : ¬ (i : ℕ) = (k : ℕ) + 1 := fun e => h e.symm
      rw [if_neg h, if_neg h', zero_mul]
  rw [Finset.sum_congr rfl fun k _ => hterm k, sum_ite_val_add_eq]
  have hi := i.isLt
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    by_cases h1 : 1 ≤ (i : ℕ) ∧ (i : ℕ) - 1 < n + 1
    · rw [dif_pos h1]
      have e1 : (i : ℕ) - 1 + 1 = (i : ℕ) := Nat.sub_add_cancel h1.1
      have e2 : ((n - ((i : ℕ) - 1) : ℕ) : ℤ) = ((n - (i : ℕ) : ℕ) : ℤ) + 1 := by
        have : n - ((i : ℕ) - 1) = n - (i : ℕ) + 1 := by omega
        rw [this]
        push_cast
        ring
      simp only [e1, if_true, e2]
    · rw [dif_neg h1]
      have : (i : ℕ) = 0 := by omega
      rw [this]
      simp
  · rw [if_neg h]
    have hne : (i : ℕ) ≠ (j : ℕ) := fun e => h (Fin.ext e)
    by_cases h1 : 1 ≤ (i : ℕ) ∧ (i : ℕ) - 1 < n + 1
    · rw [dif_pos h1]
      have e1 : (i : ℕ) - 1 + 1 = (i : ℕ) := Nat.sub_add_cancel h1.1
      simp only [e1, hne, if_false, mul_zero]
    · rw [dif_neg h1]

/-- The identity behind the commutator relation:
`(v - v⁻¹) ([a + 1] [b] - [a] [b + 1]) = v ^ (b - a) - v ^ (a - b)`. -/
theorem sub_inv_mul_qInt_mul_sub (a b : ℕ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) *
        (qInt v ((a : ℤ) + 1) * qInt v (b : ℤ) - qInt v (a : ℤ) * qInt v ((b : ℤ) + 1)) =
      ((v ^ ((b : ℤ) - (a : ℤ)) : Rˣ) : R) - ((v ^ ((a : ℤ) - (b : ℤ)) : Rˣ) : R) := by
  have ha := sub_inv_mul_qInt v (a : ℤ)
  have hb := sub_inv_mul_qInt v (b : ℤ)
  have h1 := qInt_natCast_succ v a
  have h2 := qInt_natCast_succ v b
  have e1 : ((v ^ ((b : ℤ) - (a : ℤ)) : Rˣ) : R) =
      ((v ^ (b : ℤ) : Rˣ) : R) * ((v ^ (-(a : ℤ)) : Rˣ) : R) := by
    rw [← val_zpow_add]
    exact val_zpow_congr v (by ring)
  have e2 : ((v ^ ((a : ℤ) - (b : ℤ)) : Rˣ) : R) =
      ((v ^ (a : ℤ) : Rˣ) : R) * ((v ^ (-(b : ℤ)) : Rˣ) : R) := by
    rw [← val_zpow_add]
    exact val_zpow_congr v (by ring)
  rw [h1, h2, e1, e2]
  linear_combination ((v ^ (-(a : ℤ)) : Rˣ) : R) * hb - ((v ^ (-(b : ℤ)) : Rˣ) : R) * ha

/-- The commutator relation in division-free form: `(v - v⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem commutator :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) • (E v n * F v n - F v n * E v n) = K v n - Kinv v n := by
  ext i j
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, E_mul_F_apply, F_mul_E_apply,
    K, Kinv, Matrix.diagonal_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    have key := sub_inv_mul_qInt_mul_sub v (i : ℕ) (n - (i : ℕ))
    have e1 : ((v ^ (((n - (i : ℕ) : ℕ) : ℤ) - ((i : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) : Rˣ) : R) :=
      val_zpow_congr v (by push_cast [Nat.cast_sub hi]; ring)
    have e2 : ((v ^ (((i : ℕ) : ℤ) - ((n - (i : ℕ) : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ (2 * ((i : ℕ) : ℤ) - (n : ℤ)) : Rˣ) : R) :=
      val_zpow_congr v (by push_cast [Nat.cast_sub hi]; ring)
    rw [e1, e2] at key
    rw [← key]
    ring
  · rw [if_neg h, if_neg h, if_neg h, if_neg h]
    ring

/-- `EDiv 0 = 1`. -/
theorem EDiv_zero : EDiv v n 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  rw [EDiv_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hne : ¬ (i : ℕ) + 0 = (j : ℕ) := fun e => h (Fin.ext (by simpa using e))
    rw [if_neg h, if_neg hne]

/-- `FDiv 0 = 1`. -/
theorem FDiv_zero : FDiv v n 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  rw [FDiv_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have hne : ¬ (i : ℕ) = (j : ℕ) + 0 := fun e => h (Fin.ext (by simpa using e))
    rw [if_neg h, if_neg hne]

/-- The absorption rule with truncated subtraction:
`[m choose r] * [m - r] = [r + 1] * [m choose r + 1]`; both sides vanish for `m ≤ r`. -/
theorem qBinomial_mul_qInt_sub (m r : ℕ) :
    qBinomial v m r * qInt v ((m - r : ℕ) : ℤ) = qInt v ((r : ℤ) + 1) * qBinomial v m (r + 1) := by
  rw [qInt_mul_qBinomial_succ]
  by_cases h : r ≤ m
  · rw [Nat.cast_sub h]
    ring
  · rw [qBinomial_eq_zero_of_lt v (lt_of_not_ge h)]
    simp

/-- `EDiv r * E = [r + 1] EDiv (r + 1)`. -/
theorem EDiv_mul_E (r : ℕ) :
    EDiv v n r * E v n = qInt v ((r : ℤ) + 1) • EDiv v n (r + 1) := by
  rw [EDiv, E, up_mul_up, EDiv, smul_up]
  congr 1
  funext i
  rw [← qBinomial_mul_qInt_sub, Nat.sub_add_eq]

/-- `FDiv r * F = [r + 1] FDiv (r + 1)`. -/
theorem FDiv_mul_F (r : ℕ) :
    FDiv v n r * F v n = qInt v ((r : ℤ) + 1) • FDiv v n (r + 1) := by
  rw [FDiv, F, down_mul_down, FDiv, smul_down]
  congr 1
  funext i
  rw [← qBinomial_mul_qInt_sub]

/-- The powers of `E` are the quantum factorial multiples of the divided powers:
`E ^ r = [r]! EDiv r`. -/
theorem E_pow (r : ℕ) : E v n ^ r = qFactorial v r • EDiv v n r := by
  induction r with
  | zero => rw [pow_zero, qFactorial_zero, one_smul, EDiv_zero]
  | succ r ih =>
    rw [pow_succ, ih, Matrix.smul_mul, EDiv_mul_E, smul_smul, qFactorial_succ]

/-- The powers of `F` are the quantum factorial multiples of the divided powers:
`F ^ r = [r]! FDiv r`. -/
theorem F_pow (r : ℕ) : F v n ^ r = qFactorial v r • FDiv v n r := by
  induction r with
  | zero => rw [pow_zero, qFactorial_zero, one_smul, FDiv_zero]
  | succ r ih =>
    rw [pow_succ, ih, Matrix.smul_mul, FDiv_mul_F, smul_smul, qFactorial_succ]

/-- The divided powers of `E` of order larger than `n` vanish on the Weyl module. -/
theorem EDiv_eq_zero_of_lt {r : ℕ} (h : n < r) : EDiv v n r = 0 :=
  up_eq_zero_of_lt h _

/-- The divided powers of `F` of order larger than `n` vanish on the Weyl module. -/
theorem FDiv_eq_zero_of_lt {r : ℕ} (h : n < r) : FDiv v n r = 0 :=
  down_eq_zero_of_lt h _

/-- `E ^ (n + 1) = 0` on the Weyl module of highest weight `n`. -/
theorem E_pow_succ : E v n ^ (n + 1) = 0 := by
  rw [E_pow, EDiv_eq_zero_of_lt v n (Nat.lt_succ_self n), smul_zero]

/-- `F ^ (n + 1) = 0` on the Weyl module of highest weight `n`. -/
theorem F_pow_succ : F v n ^ (n + 1) = 0 := by
  rw [F_pow, FDiv_eq_zero_of_lt v n (Nat.lt_succ_self n), smul_zero]

/-- The top divided power of `E` sends the lowest weight vector `e_n` to the highest weight
vector `e_0`: the entry of `EDiv n` in position `(0, n)` is `1`. -/
theorem EDiv_self_apply : EDiv v n n 0 (Fin.last n) = 1 := by
  rw [EDiv_apply]
  simp

/-- The top divided power of `F` sends the highest weight vector `e_0` to the lowest weight
vector `e_n`: the entry of `FDiv n` in position `(n, 0)` is `1`. -/
theorem FDiv_self_apply : FDiv v n n (Fin.last n) 0 = 1 := by
  rw [FDiv_apply]
  simp

/-- The trace of `K` on the Weyl module of highest weight `n` is the quantum integer `[n + 1]`. -/
theorem trace_K : Matrix.trace (K v n) = qInt v ((n : ℤ) + 1) := by
  have h := qInt_natCast v (n + 1)
  push_cast at h
  rw [h, Matrix.trace, ← Fin.sum_univ_eq_sum_range
    (fun i => ((v ^ ((n : ℤ) + 1 - 1 - 2 * (i : ℤ)) : Rˣ) : R)) (n + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, K, Matrix.diagonal_apply_eq]
  exact val_zpow_congr v (by ring)

end Generators

section Map

variable {S : Type*} [CommRing S] (f : R →+* S) (v : Rˣ) (n : ℕ)

/-- Base change of a matrix of type `up`. -/
theorem map_up (r : ℕ) (c : ℕ → R) : (up n r c).map f = up n r fun i => f (c i) := by
  ext i j
  rw [Matrix.map_apply, up_apply, up_apply]
  split_ifs
  · rfl
  · exact map_zero f

/-- Base change of a matrix of type `down`. -/
theorem map_down (r : ℕ) (c : ℕ → R) : (down n r c).map f = down n r fun i => f (c i) := by
  ext i j
  rw [Matrix.map_apply, down_apply, down_apply]
  split_ifs
  · rfl
  · exact map_zero f

/-- The matrix of `E` is compatible with ring homomorphisms. -/
theorem map_E : (E v n).map f = E (Units.map (f : R →* S) v) n := by
  rw [E, map_up, E]
  congr 1
  funext i
  exact map_qInt v f _

/-- The matrix of `F` is compatible with ring homomorphisms. -/
theorem map_F : (F v n).map f = F (Units.map (f : R →* S) v) n := by
  rw [F, map_down, F]
  congr 1
  funext i
  exact map_qInt v f _

/-- The matrix of a divided power of `E` is compatible with ring homomorphisms. -/
theorem map_EDiv (r : ℕ) : (EDiv v n r).map f = EDiv (Units.map (f : R →* S) v) n r := by
  rw [EDiv, map_up, EDiv]
  congr 1
  funext i
  exact map_qBinomial v f _ _

/-- The matrix of a divided power of `F` is compatible with ring homomorphisms. -/
theorem map_FDiv (r : ℕ) : (FDiv v n r).map f = FDiv (Units.map (f : R →* S) v) n r := by
  rw [FDiv, map_down, FDiv]
  congr 1
  funext i
  exact map_qBinomial v f _ _

/-- The matrix of `K` is compatible with ring homomorphisms. -/
theorem map_K : (K v n).map f = K (Units.map (f : R →* S) v) n := by
  rw [K, K, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext i
  exact map_val_zpow v f _

/-- The matrix of `K⁻¹` is compatible with ring homomorphisms. -/
theorem map_Kinv : (Kinv v n).map f = Kinv (Units.map (f : R →* S) v) n := by
  rw [Kinv, Kinv, Matrix.diagonal_map (map_zero f)]
  congr 1
  funext i
  exact map_val_zpow v f _

end Map

end Sl2Weyl

end QuantumGroup
