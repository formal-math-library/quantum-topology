/-
Gaussian binomial coefficients in their balanced and unbalanced forms.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Gaussian binomial coefficients

The Gaussian binomial coefficients at `v ^ 2` differ from the balanced ones at `v` by a power of
`v`.

## Main results

* `SharedLemmasB.GaussianBinomials.qBinomial_sq`: the two forms compared.
-/

namespace SharedLemmasB.GaussianBinomials

variable {R : Type*} [CommRing R]

/-- The Gaussian polynomial at `v ^ 2` is `v ^ (k (n - k))` times the balanced coefficient. -/
theorem qBinomialNat_sq (v : Rˣ) (n k : ℕ) :
    qBinomialNat (v ^ 2) n k =
      ((v ^ ((k : ℤ) * (n - k)) : Rˣ) : R) * QuantumGroup.qBinomial v n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomialNat, QuantumGroup.qBinomial]
  | succ n ih =>
    cases k with
    | zero => simp [qBinomialNat, QuantumGroup.qBinomial]
    | succ k =>
      rw [qBinomialNat, ih, ih, QuantumGroup.qBinomial_succ_succ', mul_add, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
        ← zpow_add, ← pow_mul, ← zpow_natCast, ← zpow_add, add_comm]
      push_cast
      congr 4 <;> ring

/-- The Gaussian binomial coefficient at `v ^ 2` is `v ^ (k (n - k))` times the balanced one at
`v`. -/
theorem qBinomial_sq (v : Rˣ) (n k : ℕ) :
    qBinomial (v ^ 2) (n : ℤ) k =
      ((v ^ ((k : ℤ) * (n - k)) : Rˣ) : R) * QuantumGroup.qBinomial v n k :=
  qBinomialNat_sq v n k

end SharedLemmasB.GaussianBinomials
