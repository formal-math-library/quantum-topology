import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Published3.QuantumSl2.CrossingMatrix

/-!
# The transform of Kashaev's R-matrix

The discrete Fourier transform of Kashaev's R-matrix at a primitive `N`-th root of unity `q` is the
official matrix of a positive crossing of two `N`-dimensional modules of quantum `sl₂`, up to a
factor and a diagonal change of basis.  The crossing is taken at a fourth root `A` of `q` with
`A ^ (2 * N) = -1`, such as `exp (π i / 2N)` for `q = exp (2 π i / N)`.

## Main results

* `Published3.Links.KashaevEntry.rootCoeff_eq`: the entries.
* `Published3.Links.KashaevEntry.rootCoeff_mul_diagonal`: the change of basis.
-/

open Canon (qPochhammer)
open Canon.Kashaev (rootCoeff qPochhammer_succ qPochhammer_ne_zero)
open QuantumGroup

namespace Published3.Links.KashaevEntry

variable {K : Type*} [Field K]

section Factorial

variable (v : Kˣ)

/-- A q-Pochhammer symbol at `v ^ 2` is a quantum factorial at `v`, up to a factor. -/
theorem qPochhammer_sq (m : ℕ) : qPochhammer ((v : K) ^ 2) m =
    (((v⁻¹ : Kˣ) : K) - v) ^ m * (v : K) ^ (m + 1).choose 2 * qFactorial v m := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    have h := sub_inv_mul_qInt v ((m : ℤ) + 1)
    have hv : ((v ^ (-((m : ℤ) + 1)) : Kˣ) : K) * (v : K) ^ (m + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
      simp
    have hp : ((v ^ ((m : ℤ) + 1) : Kˣ) : K) = (v : K) ^ (m + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
      simp
    rw [qPochhammer_succ, ih, qFactorial_succ, Nat.choose_succ_succ' (m + 1), Nat.choose_one_right,
      pow_add, pow_succ (_ - _), ← pow_mul, mul_comm 2, pow_mul]
    rw [hp] at h
    linear_combination ((((v⁻¹ : Kˣ) : K) - v) ^ m * (v : K) ^ (m + 1).choose 2 *
      qFactorial v m) * ((v : K) ^ (m + 1) * h - hv)

variable {v} {n : ℕ} (hq : IsPrimitiveRoot ((v : K) ^ 2) (n + 1)) (hv : v ^ (n + 1) = -1)
include hq hv

/-- Complementary quantum factorials multiply to `[n]!`. -/
theorem qFactorial_sub_mul {m : ℕ} (hm : m ≤ n) :
    qFactorial v (n - m) * qFactorial v m = qFactorial v n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := fun h => by
      refine hq.pow_ne_one_of_pos_of_lt one_ne_zero (by omega) ?_
      rw [pow_one, pow_two]
      nth_rw 2 [sub_eq_zero.1 h]
      simp
    have hr : qInt v ((n : ℤ) - m) = qInt v ((m : ℤ) + 1) := by
      refine mul_left_cancel₀ h2 ?_
      rw [sub_inv_mul_qInt, sub_inv_mul_qInt]
      have h₁ : v ^ ((n : ℤ) - m) = -v ^ (-((m : ℤ) + 1)) := by
        rw [show (n : ℤ) - m = (n + 1 : ℕ) + -((m : ℤ) + 1) by push_cast; ring, zpow_add,
          zpow_natCast, hv, neg_one_mul]
      have h₂ : v ^ (-((n : ℤ) - m)) = -v ^ ((m : ℤ) + 1) := by
        rw [zpow_neg, h₁, zpow_neg, inv_neg, inv_inv]
      rw [h₁, h₂, Units.val_neg, Units.val_neg]
      ring
    rw [← ih (by omega), show n - m = n - (m + 1) + 1 by omega, qFactorial_succ, qFactorial_succ,
      show ((n - (m + 1) : ℕ) : ℤ) + 1 = n - m by omega, hr]
    ring

/-- The quantum binomial coefficient of the step from `a + k` to `a`, in the label `a + k`. -/
theorem qBinomial_sub_mul {a k : ℕ} (h : a + k ≤ n) :
    qBinomial v (n - a) k * (qFactorial v k * qFactorial v a) = qFactorial v (a + k) := by
  have h₁ := qBinomial_mul_qFactorial v (show k ≤ n - a by omega)
  have h₂ := qFactorial_sub_mul hq hv (show a ≤ n by omega)
  have h₀ : qFactorial v (n - (a + k)) ≠ 0 := fun h₀ =>
    qPochhammer_ne_zero hq (show n - (a + k) < n + 1 by omega)
      (by rw [qPochhammer_sq, h₀, mul_zero])
  rw [← qFactorial_sub_mul hq hv h, ← h₁, Nat.sub_sub] at h₂
  exact mul_left_cancel₀ h₀ (by linear_combination h₂)

end Factorial

/-- The power of `A ^ 2` to a triangular number. -/
theorem sq_pow_choose (A : Kˣ) (m : ℕ) :
    (A ^ 2) ^ (m + 1).choose 2 = A ^ ((m : ℤ) * (m + 1)) := by
  have h := Nat.add_one_mul_choose_eq m 1
  rw [Nat.choose_one_right] at h
  rw [← pow_mul, ← zpow_natCast]
  congr 1
  push_cast
  zify at h
  linear_combination -h

variable {A : Kˣ} {n : ℕ} (hq : IsPrimitiveRoot ((A : K) ^ 4) (n + 1))
  (hA : A ^ (2 * (n + 1)) = -1)
include hq hA

/-- **The entries** of the transform of Kashaev's R-matrix are those of the official matrix of a
positive crossing, up to units. -/
theorem rootCoeff_eq {i j i' j' : Fin (n + 1)} (hi : i' ≤ i) (h : (i' : ℕ) + j' = i + j) :
    rootCoeff ((A : K) ^ 4) (n + 1) i j (i - i') =
      ((A ^ (4 - (n : ℤ) ^ 2 + (i' ^ 2 + j' ^ 2) - (i ^ 2 + j ^ 2)) *
        (-A ^ 2) ^ ((j' : ℤ) - i) : Kˣ) : K) * SlTwoCrossing.matrix A 1 n n (i', j') (i, j) := by
  obtain ⟨i, hin⟩ := i
  obtain ⟨j', hjn⟩ := j'
  obtain ⟨a, han⟩ := i'
  obtain ⟨b, hbn⟩ := j
  simp only [Fin.mk_le_mk] at hi h ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain rfl : j' = b + k := by omega
  have hv : (A ^ 2) ^ (n + 1) = -1 := by rw [← pow_mul, hA]
  have h4 : (A : K) ^ 4 = ((A ^ 2 : Kˣ) : K) ^ 2 := by push_cast; ring
  rw [h4] at hq
  have h₁ := qBinomial_sub_mul hq hv (show a + k ≤ n by omega)
  have h₂ := qBinomial_mul_qFactorial (A ^ 2) (show k ≤ b + k by omega)
  rw [SlTwoCrossing.matrix, if_pos ⟨hi, h⟩, rootCoeff, if_pos ⟨by omega, by omega⟩, h4,
    SlTwoCrossing.coeff, SlTwoCrossing.cartanExponent]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, if_true, Units.val_one, one_mul, zpow_one,
    zpow_neg] at h₂ ⊢
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (qPochhammer_ne_zero hq hbn)
    (qPochhammer_ne_zero hq (by omega))) (qPochhammer_ne_zero hq han))]
  have hexp : ((A ^ 2) ^ 2) ^ (1 + ((a + k : ℕ) : ℤ) * b + b - b * k) *
      ((A ^ 2) ^ (b + k + 1).choose 2 * (A ^ 2) ^ (a + k + 1).choose 2) =
      A ^ (4 - (n : ℤ) ^ 2 + (a ^ 2 + (b + k : ℕ) ^ 2) - ((a + k : ℕ) ^ 2 + b ^ 2)) *
        (-A ^ 2) ^ (((b + k : ℕ) : ℤ) - (a + k : ℕ)) *
        A ^ (((n : ℤ) - 2 * a) * (n - 2 * (b + k : ℕ))) *
        (-1) ^ k * ((A ^ 2) ^ k.choose 2 * (A ^ 2) ^ (b + 1).choose 2 *
          (A ^ 2) ^ (k + 1).choose 2 * (A ^ 2) ^ (a + 1).choose 2) := by
    have hc : (A ^ 2) ^ k.choose 2 = A ^ ((k : ℤ) * (k - 1)) := by
      rcases k with _ | k
      · simp
      · rw [sq_pow_choose]
        congr 1
        push_cast
        ring
    have h1 : A ^ (4 * ((n : ℤ) + 1) * a) = 1 := by
      rw [show 4 * ((n : ℤ) + 1) * a = (2 * (n + 1) : ℕ) * (2 * a) by push_cast; ring, zpow_mul,
        zpow_natCast, hA, zpow_mul]
      simp
    rw [hc, sq_pow_choose, sq_pow_choose, sq_pow_choose, sq_pow_choose, sq_pow_choose,
      neg_eq_neg_one_mul (A ^ 2), ← hA, ← mul_one (_ * _ * _ * _ * _), ← h1]
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  replace hexp := congrArg (Units.val (α := K)) hexp
  simp only [qPochhammer_sq]
  rw [← h₁, ← h₂]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Units.val_zpow_eq_zpow_val] at hexp ⊢
  rw [← neg_sub _ ((A : K) ^ 2), neg_pow]
  generalize (((A ^ 2)⁻¹ : Kˣ) : K) - (A : K) ^ 2 = u
  linear_combination u ^ (a + b + 2 * k) * qFactorial (A ^ 2) k ^ 2 * qFactorial (A ^ 2) a *
    qFactorial (A ^ 2) b * qBinomial (A ^ 2) (n - a) k * qBinomial (A ^ 2) (b + k) k * hexp

/-- **The transform of Kashaev's R-matrix** takes the labels `(i, j)` of the two strands to
`(j + k, i - k)`.  It is the official matrix of a positive crossing, followed by the flip of the two
strands, up to a factor and a diagonal change of basis. -/
theorem rootCoeff_mul_diagonal :
    (Matrix.of fun p' p : Fin (n + 1) × Fin (n + 1) =>
      if p'.2 ≤ p.1 ∧ (p'.2 : ℕ) + p'.1 = p.1 + p.2 then
        rootCoeff ((A : K) ^ 4) (n + 1) p.1 p.2 (p.1 - p'.2) else 0) *
      Matrix.diagonal (fun p => (A : K) ^ ((p.1 : ℕ) ^ 2 + (p.2 : ℕ) ^ 2) *
        (-(A : K) ^ 2) ^ (p.1 : ℕ)) =
    (A : K) ^ (4 - (n : ℤ) ^ 2) •
      (Matrix.diagonal (fun p => (A : K) ^ ((p.1 : ℕ) ^ 2 + (p.2 : ℕ) ^ 2) *
        (-(A : K) ^ 2) ^ (p.1 : ℕ)) * (SlTwoCrossing.matrix A 1 n n).submatrix Prod.swap id) := by
  ext ⟨j', i'⟩ ⟨i, j⟩
  simp only [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply,
    Matrix.submatrix_apply, Prod.swap_prod_mk, id, smul_eq_mul]
  split_ifs with h
  · have he : A ^ (4 - (n : ℤ) ^ 2 + (i' ^ 2 + j' ^ 2) - (i ^ 2 + j ^ 2)) *
        (-A ^ 2) ^ ((j' : ℤ) - i) * (A ^ ((i : ℕ) ^ 2 + (j : ℕ) ^ 2) * (-A ^ 2) ^ (i : ℕ)) =
        A ^ (4 - (n : ℤ) ^ 2) * (A ^ ((j' : ℕ) ^ 2 + (i' : ℕ) ^ 2) * (-A ^ 2) ^ (j' : ℕ)) := by
      rw [zpow_sub (-A ^ 2), zpow_natCast, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel_right,
        ← mul_assoc, ← zpow_natCast A (_ ^ 2 + _), ← zpow_natCast A (_ ^ 2 + _), ← zpow_add,
        ← zpow_add]
      congr 2
      push_cast
      ring
    replace he := congrArg (Units.val (α := K)) he
    rw [rootCoeff_eq hq hA h.1 h.2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_zpow_eq_zpow_val] at he ⊢
    linear_combination SlTwoCrossing.matrix A 1 n n (i', j') (i, j) * he
  · rw [SlTwoCrossing.matrix, if_neg h]
    simp

end Published3.Links.KashaevEntry
