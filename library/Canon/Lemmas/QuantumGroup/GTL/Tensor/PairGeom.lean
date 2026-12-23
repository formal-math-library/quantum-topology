/-
The pairing of two logarithms on geometric sequences.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Rational
import Mathlib.Data.Nat.Choose.Sum

/-!
# The pairing of two geometric sequences

`pairCoeff δ t t'` is the bilinear pairing of two logarithms that enters the factors of the
meromorphic tensor structure and the commutative R-matrix.  It sends the sequences
`α ^ (p + 1) / (p + 1)` and `β ^ (q + 1) / (q + 1)` to a combination of the logarithms of four
linear factors.

## Main results

* `QuantumGroup.GTL.pairCoeff_geomSeq`
-/

noncomputable section

open Finset Polynomial LinearRecurrence

namespace QuantumGroup.GTL

/-- The coefficient of `t p * t' q` in the term `m` of the pairing with shift `δ`. -/
def pairScalar (δ : ℂ) (m p q : ℕ) : ℂ :=
  (-1) ^ (p + 1) * ((p + 1 : ℕ) * (p + q + 1).choose (p + 1) : ℕ) *
    ((m - 1).choose (m - (p + q + 2)) : ℕ) * (-δ) ^ (m - (p + q + 2))

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The pairing of two sequences with shift `δ`. -/
def pairCoeff (δ : ℂ) (t t' : ℕ → R) (m : ℕ) : R :=
  ∑ p ∈ range m, ∑ q ∈ range (m - 1 - p), pairScalar δ m p q • (t p * t' q)

/-- The pairing is additive in the first sequence. -/
theorem pairCoeff_add_left (δ : ℂ) (t₁ t₂ t' : ℕ → R) :
    pairCoeff δ (t₁ + t₂) t' = pairCoeff δ t₁ t' + pairCoeff δ t₂ t' := by
  ext m
  simp [pairCoeff, add_mul, sum_add_distrib]

/-- The pairing is additive in the second sequence. -/
theorem pairCoeff_add_right (δ : ℂ) (t t₁ t₂ : ℕ → R) :
    pairCoeff δ t (t₁ + t₂) = pairCoeff δ t t₁ + pairCoeff δ t t₂ := by
  ext m
  simp [pairCoeff, mul_add, sum_add_distrib]

/-- The pairing of differences. -/
theorem pairCoeff_sub_sub (δ : ℂ) (a b c d : ℕ → R) :
    pairCoeff δ (a - b) (c - d) =
      pairCoeff δ a c - pairCoeff δ a d - (pairCoeff δ b c - pairCoeff δ b d) := by
  ext m
  simp [pairCoeff, mul_sub, sub_mul, smul_sub, sum_sub_distrib]
  abel

/-- An algebra map commutes with the pairing. -/
theorem map_pairCoeff {S : Type*} [Ring S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (δ : ℂ) (t t' : ℕ → R)
    (m : ℕ) : φ (pairCoeff δ t t' m) = pairCoeff δ (fun p => φ (t p)) (fun q => φ (t' q)) m := by
  simp [pairCoeff]

/-- The geometric sequence `α ^ (p + 1) / (p + 1)`. -/
def geomSeq (α : R) (p : ℕ) : R :=
  ((p : ℂ) + 1)⁻¹ • α ^ (p + 1)

/-- A sum of geometric sequences. -/
def geomSum (u : Multiset R) (p : ℕ) : R :=
  (u.map (geomSeq · p)).sum

/-- The sum of one more geometric sequence. -/
theorem geomSum_cons (α : R) (u : Multiset R) :
    geomSum (α ::ₘ u) = geomSeq α + geomSum u :=
  funext fun p => by simp [geomSum]

end Ring

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- An algebra map commutes with the geometric sums. -/
theorem map_geomSum {S : Type*} [CommRing S] [Algebra ℂ S] (φ : R →ₐ[ℂ] S) (u : Multiset R)
    (p : ℕ) : φ (geomSum u p) = geomSum (u.map φ) p := by
  simp [geomSum, geomSeq, map_multiset_sum, Multiset.map_map]

omit [Algebra ℂ R] in
/-- A difference of powers by the binomial theorem. -/
private theorem add_pow_sub_pow (a b : R) (n : ℕ) :
    (a + b) ^ n - b ^ n =
      ∑ q ∈ range n, a ^ (q + 1) * b ^ (n - (q + 1)) * (n.choose (q + 1) : ℕ) := by
  rw [add_pow, sum_range_succ']
  simp

/-- **The pairing of two geometric sequences.** -/
theorem pairCoeff_geomSeq (δ : ℂ) (α β : R) :
    pairCoeff δ (geomSeq α) (geomSeq β) =
      linearLog (β + algebraMap ℂ R (-δ)) + linearLog (-α + algebraMap ℂ R (-δ)) -
        (linearLog (-α + (β + algebraMap ℂ R (-δ))) + linearLog (algebraMap ℂ R (-δ))) := by
  ext m
  set D : R := algebraMap ℂ R (-δ) with hD
  have key : (m : ℂ) • pairCoeff δ (geomSeq α) (geomSeq β) m =
      ((-α + (β + D)) ^ m - (β + D) ^ m) - ((-α + D) ^ m - D ^ m) := by
    simp only [add_pow_sub_pow, ← sum_sub_distrib, ← sub_mul, ← mul_sub, pairCoeff, smul_sum,
      sum_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    rw [show m - 1 - p = m - (p + 1) by omega]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    have hsub : m - (p + 1) - (q + 1) = m - (p + q + 2) := by omega
    have h1 : m * (m - 1).choose (m - (p + q + 2)) = m.choose (p + q + 2) * (p + q + 2) := by
      obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, show M + 1 - (p + q + 2) = M - (p + q + 1) by omega,
        Nat.choose_symm (by omega)]
      exact Nat.add_one_mul_choose_eq M (p + q + 1)
    have h2 : (p + q + 2) * (p + q + 1).choose (p + 1) =
        (p + q + 2).choose (p + 1) * (q + 1) := by
      have := Nat.add_one_mul_choose_eq (p + q + 1) q
      rw [show (p + q + 1 + 1).choose (q + 1) = (p + q + 2).choose (p + 1) from
          (Nat.choose_symm_of_eq_add (by ring)).symm,
        show (p + q + 1).choose q = (p + q + 1).choose (p + 1) from
          (Nat.choose_symm_of_eq_add (by ring)).symm] at this
      exact this
    have h3 : m.choose (p + q + 2) * (p + q + 2).choose (p + 1) =
        m.choose (p + 1) * (m - (p + 1)).choose (q + 1) := by
      rw [Nat.choose_mul (by omega), show p + q + 2 - (p + 1) = q + 1 by omega]
    have hnat : m * (m - 1).choose (m - (p + q + 2)) * (p + q + 1).choose (p + 1) =
        m.choose (p + 1) * (m - (p + 1)).choose (q + 1) * (q + 1) := by
      rw [h1, mul_assoc, h2, ← mul_assoc, h3]
    have hc : (m : ℂ) * pairScalar δ m p q * (((p : ℂ) + 1)⁻¹ * ((q : ℂ) + 1)⁻¹) =
        (-1) ^ (p + 1) * (-δ) ^ (m - (p + q + 2)) *
          (m.choose (p + 1) * (m - (p + 1)).choose (q + 1) : ℕ) := by
      have hp1 : (p : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero p
      have hq1 : (q : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero q
      have hn := congrArg (Nat.cast : ℕ → ℂ) hnat
      rw [pairScalar]
      push_cast at hn ⊢
      field_simp
      linear_combination (-δ) ^ (m - (p + q + 2)) * hn
    rw [geomSeq, geomSeq, smul_mul_smul_comm, smul_smul, smul_smul, hc, hsub, hD, Algebra.smul_def,
      map_mul, map_mul, map_pow, map_pow, map_natCast, map_neg, map_one, neg_pow α]
    push_cast
    ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [pairCoeff, linearLog]
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0)
    (pairCoeff δ (geomSeq α) (geomSeq β) m), key]
  simp only [linearLog, Pi.add_apply, Pi.sub_apply, smul_sub]
  abel

end QuantumGroup.GTL

end
