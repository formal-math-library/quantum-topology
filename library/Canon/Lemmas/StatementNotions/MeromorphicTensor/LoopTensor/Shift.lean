/-
Polynomials in the shift of two-sided sequences.
-/
import Canon.Lemmas.QuantumGroup.GTL.Sequence

/-!
# Two-sided sequences under the shift

The polynomials act on the sequences `ℤ → M` through the shift `c ↦ (k ↦ c (k + 1))`.  A sequence
that satisfies the recurrences of two coprime polynomials is zero.
-/

noncomputable section

open Polynomial
open QuantumGroup

namespace StatementNotions.MeromorphicTensor

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

variable (M) in
/-- The shift of two-sided sequences. -/
abbrev seqShift : Module.End ℂ (ℤ → M) :=
  LinearMap.funLeft ℂ M (· + 1)

/-- The powers of the shift. -/
theorem seqShift_pow_apply (n : ℕ) (c : ℤ → M) (k : ℤ) : (seqShift M ^ n) c k = c (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.funLeft_apply, ih]
    push_cast
    ring_nf

/-- A polynomial in the shift is evaluated on the terms from one place on. -/
theorem aeval_seqShift_apply (p : ℂ[X]) (c : ℤ → M) (k : ℤ) :
    aeval (seqShift M) p c k = GTL.evalSeq (fun n : ℕ => c (k + n)) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, GTL.evalSeq_X_pow,
      map_pow, aeval_X, LinearMap.smul_apply, Pi.smul_apply, seqShift_pow_apply]

/-- A polynomial in the shift as a sum over its coefficients. -/
theorem aeval_seqShift_eq_sum (p : ℂ[X]) (c : ℤ → M) (k : ℤ) :
    aeval (seqShift M) p c k = ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • c (k + n) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by
    rw [LinearMap.smul_apply, Pi.smul_apply, seqShift_pow_apply]

/-- The polynomial with given coefficients in the shift. -/
theorem aeval_seqShift_sum (m : ℕ) (a : ℕ → ℂ) (c : ℤ → M) (k : ℤ) :
    aeval (seqShift M) (∑ n ∈ Finset.range m, C (a n) * X ^ n) c k =
      ∑ n ∈ Finset.range m, a n • c (k + n) := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by
    rw [← smul_eq_C_mul, map_smul, map_pow, aeval_X, LinearMap.smul_apply, Pi.smul_apply,
      seqShift_pow_apply]

/-- Linear maps commute with the polynomials in the shift. -/
theorem map_aeval_seqShift (L : M →ₗ[ℂ] N) (p : ℂ[X]) (c : ℤ → M) (k : ℤ) :
    L (aeval (seqShift M) p c k) = aeval (seqShift N) p (fun k => L (c k)) k := by
  simp only [aeval_seqShift_eq_sum, map_sum, map_smul]

/-- Scaling the variable of a polynomial scales the terms of the sequence. -/
theorem aeval_seqShift_comp {a : ℂ} (ha : a ≠ 0) (p : ℂ[X]) (c : ℤ → M) (k : ℤ) :
    aeval (seqShift M) (p.comp (C a * X)) c k =
      a ^ (-k) • aeval (seqShift M) p (fun k => a ^ k • c k) k := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    rw [add_comp, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply,
      Pi.add_apply, hp, hr, smul_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_comp, X_pow_comp, mul_pow, ← map_pow,
      ← smul_eq_C_mul, map_smul, map_smul, map_smul, map_pow, aeval_X, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      seqShift_pow_apply, seqShift_pow_apply, smul_comm (a ^ (-k)), smul_smul (a ^ (-k)),
      ← zpow_add₀ ha, neg_add_cancel_left, zpow_natCast]

/-- **A sequence with the recurrences of two coprime polynomials is zero.** -/
theorem eq_zero_of_isCoprime {p e : ℂ[X]} (h : IsCoprime p e) {c : ℤ → M}
    (hp : aeval (seqShift M) p c = 0) (he : aeval (seqShift M) e c = 0) : c = 0 := by
  obtain ⟨a, b, hab⟩ := h
  have h1 := congrArg (fun f => aeval (seqShift M) f c) hab
  simpa [hp, he] using h1.symm

/-- Two sequences on which two coprime polynomials agree are equal. -/
theorem eq_of_isCoprime {p e : ℂ[X]} (h : IsCoprime p e) {c d : ℤ → M}
    (hp : aeval (seqShift M) p c = aeval (seqShift M) p d)
    (he : aeval (seqShift M) e c = aeval (seqShift M) e d) : c = d :=
  sub_eq_zero.1 <| eq_zero_of_isCoprime h (by rw [map_sub, hp, sub_self])
    (by rw [map_sub, he, sub_self])

end StatementNotions.MeromorphicTensor

end
