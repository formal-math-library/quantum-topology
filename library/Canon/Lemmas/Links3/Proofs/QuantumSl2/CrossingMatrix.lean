import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.CrossingEntry
import Canon.Published3.QuantumSl2.CrossingMatrix

/-!
# The integral entries of a crossing of two `sl₂` colours

The entries of a crossing in the proofs about quantum invariants are those of the official crossing
matrices of quantum `sl₂`.  A proof writes the sign of the crossing as a truth value, and its entry
from the labels `(u, l)` to `(u', l')` stands in the row `(u, l)` and the column `(u', l')`.

## Main results

* `Published3.Links.SlTwoCrossing.crossingCoeff_eq`
* `Published3.Links.SlTwoCrossing.cartanExponent_eq`
* `Published3.Links.SlTwoCrossing.crossingEntry_eq`
-/

open Canon.RankOneBridge (crossingCoeff crossingEntry)

namespace Published3.Links.SlTwoCrossing

variable {R : Type*} [CommRing R]

/-- The coefficient of the R-matrix of the proofs, in the official form. -/
theorem rankOneRCoeff_eq (q : Rˣ) (k : ℕ) : Canon.rankOneRCoeff q k =
    (q : R) ^ k.choose 2 * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ k * QuantumGroup.qFactorial q k := by
  have hk : k * (k + 1) / 2 = k.choose 2 + k := by
    have h := (k + 1).choose_two_right
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_sub_cancel] at h
    rw [mul_comm, ← h, add_comm]
  have hq : (q : R) * (1 - (((q ^ 2)⁻¹ : Rˣ) : R)) = (q : R) - ((q⁻¹ : Rˣ) : R) := by
    rw [mul_sub, mul_one, ← Units.val_mul, pow_two, mul_inv, mul_inv_cancel_left]
  rw [Canon.rankOneRCoeff, QuantumGroup.otherQFactorial_eq, hk, pow_add,
    mul_assoc ((q : R) ^ k.choose 2), ← mul_pow, hq]

variable (A : Rˣ)

/-- **The coefficients** of the R-matrix and of its inverse are the official ones. -/
theorem crossingCoeff_eq (pos : Bool) (k : ℕ) :
    crossingCoeff A pos k = SlTwoCrossing.coeff A (if pos then 1 else -1) k := by
  rw [crossingCoeff, SlTwoCrossing.coeff]
  cases pos
  · generalize A ^ 2 = q
    have hk : (k : ℤ) * ((k : ℤ) - 1) = k.choose 2 + k.choose 2 := by
      have h := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
      rw [← Nat.choose_two_right] at h
      rcases k with _ | k
      · rfl
      · push_cast [← two_mul] at h ⊢
        lia
    have hq : ((q ^ (-((k : ℤ) * ((k : ℤ) - 1))) : Rˣ) : R) * (q : R) ^ k.choose 2 =
        ((q⁻¹ : Rˣ) : R) ^ k.choose 2 := by
      rw [hk, neg_add, zpow_add, zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val,
        ← Units.val_mul, inv_mul_cancel_right, ← inv_pow, Units.val_pow_eq_pow_val]
    have hs : (-1 : R) ^ k * ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ k = (((q⁻¹ : Rˣ) : R) - q) ^ k := by
      rw [← mul_pow, neg_one_mul, neg_sub]
    simp only [Bool.false_eq_true, if_false, Units.val_neg, Units.val_one, neg_neg, zpow_neg_one,
      zpow_one]
    rw [Canon.rankOneRCoeffInv, rankOneRCoeff_eq, ← hq, ← hs]
    ring
  · simp [rankOneRCoeff_eq]

/-- **The exponents** of the Cartan part are the official ones, of the labels before a positive
crossing and of the labels after a negative one. -/
theorem cartanExponent_eq (pos : Bool) (N M u l u' l' : ℕ) :
    Canon.RankOneBridge.cartanExponent pos N M u l u' l' =
      if pos then SlTwoCrossing.cartanExponent 1 N M u l
      else SlTwoCrossing.cartanExponent (-1) N M u' l' := by
  cases pos <;> simp [Canon.RankOneBridge.cartanExponent, SlTwoCrossing.cartanExponent]

/-- **The entries** of a crossing are those of the official crossing matrix. -/
theorem crossingEntry_eq (pos : Bool) {N M : ℕ} (u u' : Fin (N + 1)) (l l' : Fin (M + 1)) :
    crossingEntry A pos N M u l u' l' =
      SlTwoCrossing.matrix A (if pos then 1 else -1) N M (u, l) (u', l') := by
  rw [crossingEntry, SlTwoCrossing.matrix, cartanExponent_eq, crossingCoeff_eq,
    QuantumGroup.otherQBinom_eq, QuantumGroup.otherQBinom_eq]
  refine if_congr Iff.rfl ?_ rfl
  cases pos <;> simp <;> ring

end Published3.Links.SlTwoCrossing
