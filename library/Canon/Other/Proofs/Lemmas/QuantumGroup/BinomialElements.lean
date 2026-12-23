import Canon.Other.Proofs.Lemmas.QuantumGroup.CartanInvolution
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.QChoose

/-!
# Recursions of the binomial elements and the opposite commutation formula

The binomial element `[K; c; t]` by its top factor and by Pascal's rule in `c`, its image under
the exchange of `E` and `F`, and the formula for `F^(m) E^(n)` that this exchange gives.
-/

noncomputable section

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X} (i : I)

/-- The numerator `q^a K - q^(-a) K⁻¹` of a factor of a binomial element. -/
def kFactor (a : ℤ) : QuantumGroup R qVar :=
  (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • Ki i -
    (((qVar ^ D.d i) ^ (-a) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • K (-R.root i)

lemma kBinom_succ' (c : ℤ) (t : ℕ) :
    (kBinom i c (t + 1) : QuantumGroup R qVar) = kBinom i c t *
      ((((qVar ^ D.d i) ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((qVar ^ D.d i) ^ (-((t : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ •
          kFactor i (c - t) := by
  rw [kBinom_succ, kFactor, neg_sub]

/-- A binomial element by its top factor. -/
lemma kBinom_succ_top : ∀ (t : ℕ) (c : ℤ),
    (kBinom i c (t + 1) : QuantumGroup R qVar) =
      ((((qVar ^ D.d i) ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((qVar ^ D.d i) ^ (-((t : ℤ) + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ •
          (kFactor i c * kBinom i (c - 1) t)
  | 0, c => by rw [kBinom_succ']; simp [kBinom]
  | t + 1, c => by
    rw [kBinom_succ' i c (t + 1), kBinom_succ_top t c, kBinom_succ' i (c - 1) t]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, Nat.cast_succ]
    rw [show c - ((t : ℤ) + 1) = c - 1 - t by ring, mul_comm]

/-- A binomial element commutes with its factors. -/
lemma commute_kFactor_kBinom (a c : ℤ) (t : ℕ) :
    Commute (kFactor i a : QuantumGroup R qVar) (kBinom i c t) := by
  induction t with
  | zero => exact Commute.one_right _
  | succ t ih =>
    rw [kBinom_succ']
    refine ih.mul_right ((Commute.smul_right ?_ _))
    simp only [kFactor, Ki_eq]
    refine Commute.sub_left (Commute.sub_right ?_ ?_) (Commute.sub_right ?_ ?_) <;>
      refine (Commute.smul_right ?_ _).smul_left _ <;>
      simp [commute_iff_eq, K_mul_K, add_comm]

/-- Pascal's rule in the shift. -/
lemma kBinom_add_one (c : ℤ) (t : ℕ) :
    (kBinom i (c + 1) (t + 1) : QuantumGroup R qVar) =
      (((qVar ^ D.d i) ^ ((t : ℤ) + 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • kBinom i c (t + 1) +
        (((qVar ^ D.d i) ^ ((t : ℤ) - c) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (kBinom i c t * K (-R.root i)) := by
  have hg := qGap_ne_zero (parameterIsGeneric_qVar (D := D) i) (n := (t : ℤ) + 1) (by omega)
  have hcomm := (commute_kFactor_kBinom (R := R) i (c + 1) c t).eq
  rw [kBinom_succ_top, add_sub_cancel_right, hcomm, kBinom_succ', ← mul_smul_comm,
    ← mul_smul_comm, ← mul_smul_comm, ← mul_add]
  congr 1
  rw [inv_smul_eq_iff₀ hg]
  simp only [kFactor, smul_sub, smul_add, smul_smul, ← mul_assoc]
  rw [sub_add_eq_add_sub, add_sub_assoc, sub_eq_add_neg, ← neg_smul, ← sub_smul]
  congr 2
  · field_simp
    rw [← Units.val_mul, ← zpow_add]
    ring_nf
  · field_simp
    simp only [sub_mul, ← Units.val_mul, ← zpow_add]
    ring_nf

/-- The algebra endomorphism exchanging `E` and `F` and inverting the `K γ`. -/
def exchange : QuantumGroup R qVar →ₐ[RatFunc ℚ] QuantumGroup R qVar :=
  lift F E (fun γ => K (-γ)) cartanInvolution_rel

@[simp] lemma exchange_dividedE (r : ℕ) :
    exchange (dividedE i r : QuantumGroup R qVar) = dividedF i r := by
  simp [exchange, dividedE, dividedF]

@[simp] lemma exchange_dividedF (r : ℕ) :
    exchange (dividedF i r : QuantumGroup R qVar) = dividedE i r := by
  simp [exchange, dividedE, dividedF]

lemma exchange_kFactor (a : ℤ) :
    exchange (kFactor i a : QuantumGroup R qVar) = -kFactor i (-a) := by
  simp [exchange, kFactor, Ki_eq]

lemma exchange_kBinom (c : ℤ) : ∀ t : ℕ,
    exchange (kBinom i c t : QuantumGroup R qVar) =
      (-1 : RatFunc ℚ) ^ t • kBinom i ((t : ℤ) - 1 - c) t
  | 0 => by simp [kBinom]
  | t + 1 => by
    rw [kBinom_succ', map_mul, map_smul, exchange_kBinom c t, exchange_kFactor, kBinom_succ_top,
      (commute_kFactor_kBinom i _ _ t).eq]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, smul_neg, Nat.cast_succ,
      add_sub_cancel_right, pow_succ, neg_mul, neg_smul]
    rw [show (t : ℤ) - c - 1 = (t : ℤ) - 1 - c by ring, neg_sub]
    ring_nf

/-- The formula for `F^(m) E^(n)`. -/
lemma dividedF_mul_dividedE (m n : ℕ) :
    (dividedF i m : QuantumGroup R qVar) * dividedE i n = ∑ j ∈ Finset.range (min m n + 1),
      (-1 : RatFunc ℚ) ^ j •
        (dividedE i (n - j) * kBinom i ((m : ℤ) + n - j - 1) j * dividedF i (m - j)) := by
  have h := congrArg exchange (dividedE_mul_dividedF (R := R) (i := i) m n)
  simp only [map_mul, map_sum, exchange_dividedE, exchange_dividedF, exchange_kBinom,
    mul_smul_comm, smul_mul_assoc] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j : ℤ) - 1 - (2 * j - m - n) = m + n - j - 1 by ring]

end Canon.QuantumGroup

end
