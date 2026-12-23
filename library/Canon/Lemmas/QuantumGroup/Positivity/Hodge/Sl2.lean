/-
The commutator identities behind the Kähler identities.
-/
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NoncommRing

/-!
# Doublets of a pair of raising and lowering operators

In a `ℚ`-algebra let `L` and `Λ` be nilpotent, and let `d`, `δ` form a doublet: `d` commutes with
`L`, `δ` with `Λ`, `[Λ, d] = δ` and `[L, δ] = d`.  Then the element
`exp L * exp (-Λ) * exp L` carries `δ` to `d`.  For the exterior derivative and the
Lefschetz operator of a symplectic form this compares the derivative with its adjoint.

## Main results

* `HodgeRiemann.exp_mul_of_commutator`: conjugation by an exponential, to first order.
* `HodgeRiemann.reflection_mul_lower`: the element carries `δ` to `d`.
* `HodgeRiemann.commutator_anticommutator`: equality of the two Laplacians.
-/

namespace HodgeRiemann

variable {R : Type*} [Ring R] [Algebra ℚ R] {L Λ d δ : R}

omit [Algebra ℚ R] in
/-- Powers against an element whose commutator with the base commutes with the base. -/
theorem pow_succ_mul_of_commutator {X : R} (h : X * d = d * X + δ) (hδ : Commute X δ) (k : ℕ) :
    X ^ (k + 1) * d = d * X ^ (k + 1) + (k + 1) • (δ * X ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ' X (k + 1), mul_assoc, ih, mul_add, ← mul_assoc, h, add_mul, mul_smul_comm,
      ← mul_assoc X δ, hδ.eq, mul_assoc δ X, ← pow_succ', succ_nsmul' _ (k + 1)]
    rw [mul_assoc, add_assoc]

/-- Conjugation by an exponential of an element whose second commutator with `d` vanishes. -/
theorem exp_mul_of_commutator {X : R} (hX : IsNilpotent X) (h : X * d = d * X + δ)
    (hδ : Commute X δ) : IsNilpotent.exp X * d = (d + δ) * IsNilpotent.exp X := by
  obtain ⟨n, hn⟩ := hX
  have hn1 : X ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  have e : ∀ m, X ^ m = 0 → IsNilpotent.exp X =
      ∑ i ∈ Finset.range m, (i.factorial : ℚ)⁻¹ • X ^ i :=
    fun m hm => IsNilpotent.exp_eq_sum hm
  rw [add_mul]
  nth_rw 3 [e n hn]
  rw [e (n + 1) hn1]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => _ • (d * X ^ i))]
  have step : ∀ k : ℕ, ((k + 1).factorial : ℚ)⁻¹ • (X ^ (k + 1) * d) =
      ((k + 1).factorial : ℚ)⁻¹ • (d * X ^ (k + 1)) + (k.factorial : ℚ)⁻¹ • (δ * X ^ k) := by
    intro k
    rw [pow_succ_mul_of_commutator h hδ k, smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  simp only [step, Finset.sum_add_distrib, pow_zero, one_mul, mul_one]
  abel

/-- The element `exp L * exp (-Λ) * exp L` carries `δ` back to `d`. -/
theorem reflection_mul_lower (hL : IsNilpotent L) (hΛ : IsNilpotent Λ) (hd : Commute L d)
    (hΛd : Λ * d = d * Λ + δ) (hδ : Commute Λ δ) (hLδ : L * δ = δ * L + d) :
    IsNilpotent.exp L * IsNilpotent.exp (-Λ) * IsNilpotent.exp L * δ =
      d * (IsNilpotent.exp L * IsNilpotent.exp (-Λ) * IsNilpotent.exp L) := by
  have h1 : IsNilpotent.exp L * d = d * IsNilpotent.exp L := by
    simpa using exp_mul_of_commutator hL (δ := 0) (by simpa using hd.eq) (Commute.zero_right _)
  have h2 : IsNilpotent.exp (-Λ) * (δ + d) = d * IsNilpotent.exp (-Λ) := by
    have h4 : IsNilpotent.exp (-Λ) * δ = δ * IsNilpotent.exp (-Λ) := by
      simpa using exp_mul_of_commutator hΛ.neg (δ := 0) (by simpa using hδ.eq)
        (Commute.zero_right _)
    have h5 : IsNilpotent.exp (-Λ) * d = (d - δ) * IsNilpotent.exp (-Λ) := by
      simpa [sub_eq_add_neg] using exp_mul_of_commutator hΛ.neg (δ := -δ)
        (by rw [neg_mul, hΛd, mul_neg, neg_add]) (hδ.neg_left.neg_right)
    rw [mul_add, h4, h5, ← add_mul, add_sub_cancel]
  have h3 : IsNilpotent.exp L * δ = (δ + d) * IsNilpotent.exp L :=
    exp_mul_of_commutator hL hLδ hd
  rw [mul_assoc _ _ δ, h3, ← mul_assoc, mul_assoc _ _ (δ + d), h2, ← mul_assoc _ d, h1,
    mul_assoc d, mul_assoc d]

omit [Algebra ℚ R] in
/-- If two odd elements anticommute, the commutators with a third satisfy the identity that
makes the two Laplacians equal up to sign. -/
theorem commutator_anticommutator {e ε : R} (h : d * e + e * d = 0) (hd : Λ * d = d * Λ + δ)
    (he : Λ * e = e * Λ + ε) : d * ε + ε * d = -(e * δ + δ * e) := by
  have hδ : δ = Λ * d - d * Λ := by rw [hd]; abel
  have hε : ε = Λ * e - e * Λ := by rw [he]; abel
  have : d * ε + ε * d + (e * δ + δ * e) = Λ * (d * e + e * d) - (d * e + e * d) * Λ := by
    rw [hδ, hε]; noncomm_ring
  rw [h, mul_zero, zero_mul, sub_zero] at this
  exact eq_neg_of_add_eq_zero_left this

end HodgeRiemann
