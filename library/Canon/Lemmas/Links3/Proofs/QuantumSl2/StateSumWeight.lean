import Canon.Lemmas.Links3.Proofs.QuantumSl2.KashaevEntry
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.StateSum

/-!
# The weights of the cut state sum at a root of unity

The cut state sum of a braid word at `q = exp (2 π i / N)` has one weight for each letter, written
in q-Pochhammer symbols.  On the labels `0, …, N - 1` these weights are the entries of the official
crossing matrices of two `N`-dimensional modules of quantum `sl₂` at the fourth root
`A = exp (π i / 2N)` of `q`, up to the factor `A ^ (N - 1) ^ 2` or its inverse.

## Main results

* `Published3.Links.StateSumWeight.crossingWeight_true`: the positive letters.
* `Published3.Links.StateSumWeight.crossingWeight_false`: the negative letters.
-/

open Canon.Kashaev (qPochhammer_ne_zero)
open Canon.QuantumDilog (root isPrimitiveRoot_root)
open QuantumGroup VolumeConjecture.Expansion
open Published3.Links.KashaevEntry

namespace Published3.Links.StateSumWeight

variable {n : ℕ}

/-- A half turn of the fourth root of `exp (2 π i / (n + 1))`. -/
theorem quarterUnit_pow (n : ℕ) : quarterUnit (n + 1) ^ (2 * (n + 1)) = -1 := by
  have := quarterUnit_zpow_two_mul_natCast n.succ_ne_zero 1
  ext
  rw [Units.val_pow_eq_pow_val, ← zpow_natCast]
  simpa using this

/-- The root of unity as a square. -/
theorem root_eq (N : ℕ) : root N = ((quarterUnit N ^ 2 : ℂˣ) : ℂ) ^ 2 := by
  have := quarterUnit_zpow_four_mul N 1
  rw [zpow_one] at this
  rw [← this, Units.val_pow_eq_pow_val, ← pow_mul]
  rfl

/-- The square root of the root of unity as a square. -/
theorem halfRoot_eq (N : ℕ) : halfRoot N = ((quarterUnit N ^ 2 : ℂˣ) : ℂ) := by
  have := quarterUnit_zpow_two_mul N 1
  rw [zpow_one] at this
  rw [← this, Units.val_pow_eq_pow_val]
  rfl

/-- The power of `A ^ 2` to a triangular number. -/
private theorem pow_choose (A : ℂˣ) (k : ℕ) : (A ^ 2) ^ k.choose 2 = A ^ ((k : ℤ) * (k - 1)) := by
  rcases k with _ | k
  · simp
  · rw [sq_pow_choose]
    congr 1
    push_cast
    ring

section Monomials

variable {A : ℂˣ} (hA : A ^ (2 * (n + 1)) = -1)
include hA

/-- The full turns. -/
private theorem zpow_eq_one (k : ℤ) : A ^ (4 * ((n : ℤ) + 1) * k) = 1 := by
  rw [show 4 * ((n : ℤ) + 1) * k = (2 * (n + 1) : ℕ) * (2 * k) by push_cast; ring, zpow_mul,
    zpow_natCast, hA, zpow_mul]
  simp

/-- The monomials of a positive letter. -/
private theorem monomial_true (b d k : ℕ) : (-1) ^ (((d + k : ℕ) : ℤ) + (b + k : ℕ)) *
    (A ^ 2) ^ ((((b + k : ℕ) : ℤ) - (d + k : ℕ)) * (1 - k)) *
    ((A ^ 2) ^ 2) ^ (-((b : ℤ) * ((d + k : ℕ) + 1))) *
    ((A ^ 2) ^ (b + k + 1).choose 2 * ((A ^ 2)⁻¹) ^ (d + k + 1).choose 2 * (-1) ^ (d + k)) =
    A ^ n ^ 2 * A ^ SlTwoCrossing.cartanExponent (-1) n n (d + k) b * ((A ^ 2)⁻¹) ^ k.choose 2 *
    ((A ^ 2) ^ (b + 1).choose 2 * (A ^ 2) ^ (k + 1).choose 2 * ((A ^ 2)⁻¹) ^ (d + 1).choose 2 *
      (-1) ^ d) := by
  simp only [inv_pow, pow_choose, SlTwoCrossing.cartanExponent, ← hA]
  rw [← mul_one (A ^ n ^ 2), ← zpow_eq_one hA k]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg]
  congr 1
  push_cast
  ring

/-- The monomials of a negative letter. -/
private theorem monomial_false (a c k : ℕ) :
    (-1) ^ ((a : ℤ) + c) * (A ^ 2) ^ (((c : ℤ) - a) * (1 + k)) *
      ((A ^ 2) ^ 2) ^ ((a : ℤ) * (c + 1)) *
      ((A ^ 2) ^ (a + k + 1).choose 2 * (A ^ 2) ^ (c + k + 1).choose 2) =
    (A ^ n ^ 2)⁻¹ * A ^ SlTwoCrossing.cartanExponent 1 n n c (a + k) * (A ^ 2) ^ k.choose 2 *
      ((A ^ 2) ^ (a + 1).choose 2 * (A ^ 2) ^ (k + 1).choose 2 * (A ^ 2) ^ (c + 1).choose 2 *
        (-1) ^ k) := by
  simp only [pow_choose, SlTwoCrossing.cartanExponent, ← hA]
  rw [← mul_one (A ^ n ^ 2)⁻¹, ← zpow_eq_one hA (a + c)]
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg]
  congr 1
  push_cast
  ring

end Monomials

/-- **The positive letters.** The weight of a positive letter is an entry of the inverse of the
R-matrix. -/
theorem crossingWeight_true {a b c d : Fin (n + 1)} (hd : d ≤ a) (h : (d : ℕ) + c = a + b) :
    crossingWeight (n + 1) true (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) =
      ((quarterUnit (n + 1) ^ n ^ 2 : ℂˣ) : ℂ) *
        SlTwoCrossing.matrix (quarterUnit (n + 1)) (-1) n n (d, c) (a, b) := by
  obtain ⟨a, han⟩ := a
  obtain ⟨c, hcn⟩ := c
  obtain ⟨d, hdn⟩ := d
  obtain ⟨b, hbn⟩ := b
  simp only [Fin.mk_le_mk] at hd h ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain rfl : c = b + k := by omega
  have hA := quarterUnit_pow n
  have hq := isPrimitiveRoot_root n.succ_ne_zero
  have hq' := hq.inv
  have hri : (root (n + 1))⁻¹ = (((quarterUnit (n + 1) ^ 2)⁻¹ : ℂˣ) : ℂ) ^ 2 := by
    rw [root_eq, Units.val_inv_eq_inv_val, inv_pow]
  simp only [crossingWeight, cond_true, rootPoch, rootPochBar, halfRoot_eq] at hq hq' ⊢
  rw [hri] at hq' ⊢
  rw [root_eq] at hq ⊢
  generalize quarterUnit (n + 1) = A at *
  have hv : (A ^ 2) ^ (n + 1) = -1 := by rw [← pow_mul, hA]
  have h₁ := qBinomial_sub_mul hq hv (show d + k ≤ n by omega)
  have h₂ := qBinomial_mul_qFactorial (A ^ 2) (show k ≤ b + k by omega)
  have hexp := congrArg (Units.val (α := ℂ)) (monomial_true hA b d k)
  rw [SlTwoCrossing.matrix, if_pos ⟨hd, h⟩, SlTwoCrossing.coeff, if_neg (by decide)]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Int.toNat_natCast,
    show ((b + k : ℕ) - b : ℤ) = (k : ℕ) by push_cast; ring] at h₂ ⊢
  rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero
    (qPochhammer_ne_zero hq hbn) (qPochhammer_ne_zero hq (by omega)))
    (qPochhammer_ne_zero hq' hdn))]
  simp only [qPochhammer_sq, inv_inv, qFactorial_inv]
  rw [← h₁, ← h₂]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, neg_neg,
    zpow_neg_one, zpow_one, Units.val_zpow_eq_zpow_val] at hexp ⊢
  rw [← neg_sub (((A ^ 2)⁻¹ : ℂˣ) : ℂ), neg_pow, neg_pow _ d]
  generalize (((A ^ 2)⁻¹ : ℂˣ) : ℂ) - (A : ℂ) ^ 2 = u
  linear_combination u ^ (d + b + 2 * k) * qFactorial (A ^ 2) k ^ 2 * qFactorial (A ^ 2) d *
    qFactorial (A ^ 2) b * qBinomial (A ^ 2) (n - d) k * qBinomial (A ^ 2) (b + k) k * hexp

/-- **The negative letters.** The weight of a negative letter is an entry of the R-matrix. -/
theorem crossingWeight_false {a b c d : Fin (n + 1)} (hc : c ≤ b) (h : (c : ℕ) + d = b + a) :
    crossingWeight (n + 1) false (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) =
      (((quarterUnit (n + 1) ^ n ^ 2)⁻¹ : ℂˣ) : ℂ) *
        SlTwoCrossing.matrix (quarterUnit (n + 1)) 1 n n (c, d) (b, a) := by
  obtain ⟨a, han⟩ := a
  obtain ⟨c, hcn⟩ := c
  obtain ⟨d, hdn⟩ := d
  obtain ⟨b, hbn⟩ := b
  simp only [Fin.mk_le_mk] at hc h ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain rfl : d = a + k := by omega
  have hA := quarterUnit_pow n
  have hq := isPrimitiveRoot_root n.succ_ne_zero
  simp only [crossingWeight, cond_false, rootPoch, halfRoot_eq] at hq ⊢
  rw [root_eq] at hq ⊢
  generalize quarterUnit (n + 1) = A at *
  have hv : (A ^ 2) ^ (n + 1) = -1 := by rw [← pow_mul, hA]
  have h₁ := qBinomial_sub_mul hq hv (show c + k ≤ n by omega)
  have h₂ := qBinomial_mul_qFactorial (A ^ 2) (show k ≤ a + k by omega)
  have hexp := congrArg (Units.val (α := ℂ)) (monomial_false hA a c k)
  rw [SlTwoCrossing.matrix, if_pos ⟨hc, h⟩, SlTwoCrossing.coeff, if_pos rfl]
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Int.toNat_natCast,
    show ((c + k : ℕ) - c : ℤ) = (k : ℕ) by push_cast; ring] at h₂ ⊢
  rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero
    (qPochhammer_ne_zero hq han) (qPochhammer_ne_zero hq (by omega))) (qPochhammer_ne_zero hq hcn))]
  simp only [qPochhammer_sq]
  rw [← h₁, ← h₂]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zpow_neg_one,
    zpow_one, Units.val_zpow_eq_zpow_val] at hexp ⊢
  rw [← neg_sub (((A ^ 2)⁻¹ : ℂˣ) : ℂ), neg_pow _ k]
  generalize (((A ^ 2)⁻¹ : ℂˣ) : ℂ) - (A : ℂ) ^ 2 = u
  linear_combination u ^ (a + c + 2 * k) * qFactorial (A ^ 2) k ^ 2 * qFactorial (A ^ 2) c *
    qFactorial (A ^ 2) a * qBinomial (A ^ 2) (n - c) k * qBinomial (A ^ 2) (a + k) k * hexp

end Published3.Links.StateSumWeight
