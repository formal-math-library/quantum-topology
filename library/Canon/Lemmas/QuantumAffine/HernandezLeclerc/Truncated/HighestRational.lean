/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.ModuleRelations
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.HighestSeries
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.RationalSeries

/-!
# The eigenvalue series of a monomial of `C_1` as a rational function

The series at a node of a monomial with `a` factors `Y (k, q ^ ξ)` and `b` factors
`Y (k, q ^ (ξ + 2))` is a rational function of `z` of degree `a + b`.  The monomial on top of the
q-character of a simple module is dominant.

## Main statements

* `QuantumGroup.QuantumAffine.isRationalSeries_categoryVariables`.
* `QuantumGroup.QuantumAffine.nonneg_of_hasTopMonomial`.
-/

open Polynomial

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- A current factor with the point multiplied in is rational. -/
theorem isRationalSeries_currentFactor_pow {t : ℂ} (ht : t ≠ 0) (x : ℂ) :
    ∀ n : ℕ, IsRationalSeries (currentFactor t x ^ n) (t⁻¹ ^ n)
      ((Polynomial.C t * X - Polynomial.C x) ^ n) ((X - Polynomial.C (t * x)) ^ n)
  | 0 => by simpa using IsRationalSeries.one (R := ℂ)
  | n + 1 => by
    simp only [pow_succ]
    exact (isRationalSeries_currentFactor_pow ht x n).mul
      (by simpa using isRationalSeries_currentFactor (R := ℂ) ht x)

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- **The series of a monomial of `C_1` is rational.** -/
theorem isRationalSeries_categoryVariables [DecidableEq I] (hd : C.IsSymmetric)
    (hq : ¬ IsOfFinOrder q) {ξ : I → ℤ} {m : I × ℂˣ →₀ ℤ}
    (hsupp : ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) {k : I} {a b : ℕ}
    (ha : m (k, q ^ ξ k) = a) (hb : m (k, q ^ (ξ k + 2)) = b) :
    IsRationalSeries (PowerSeries.mk fun n => monomialEigen C.d q m (.inl (k, n)))
      (monomialEigen C.d q m (.inr (k, 0)))
      ((Polynomial.C (q : ℂ) * X - Polynomial.C ((q ^ ξ k : ℂˣ) : ℂ)) ^ a *
        (Polynomial.C (q : ℂ) * X - Polynomial.C ((q ^ (ξ k + 2) : ℂˣ) : ℂ)) ^ b)
      ((X - Polynomial.C ((q : ℂ) * (q ^ ξ k : ℂˣ))) ^ a *
        (X - Polynomial.C ((q : ℂ) * (q ^ (ξ k + 2) : ℂˣ))) ^ b) := by
  have h := (isRationalSeries_currentFactor_pow q.ne_zero ((q ^ ξ k : ℂˣ) : ℂ) a).mul
    (isRationalSeries_currentFactor_pow q.ne_zero ((q ^ (ξ k + 2) : ℂˣ) : ℂ) b)
  have hz : monomialEigen C.d q m (.inr (k, 0)) = (q : ℂ)⁻¹ ^ a * (q : ℂ)⁻¹ ^ b := by
    rw [monomialEigen_categoryVariables_zero hd hq hsupp ha hb, ← pow_add, inv_pow]
  have hD : ∀ (x : ℂ) (n : ℕ), (1 - PowerSeries.C x * PowerSeries.X) ^ n ≠ 0 := fun x n =>
    pow_ne_zero _ fun he => by simpa using congrArg PowerSeries.constantCoeff he
  have hcf : ∀ (x : ℤ) (n : ℕ), currentFactor (q : ℂ) ((q ^ x : ℂˣ) : ℂ) ^ n *
      (1 - PowerSeries.C ((q ^ (x + 1) : ℂˣ) : ℂ) * PowerSeries.X) ^ n =
        PowerSeries.C (q : ℂ) ^ n *
          (1 - PowerSeries.C ((q ^ (x - 1) : ℂˣ) : ℂ) * PowerSeries.X) ^ n := by
    intro x n
    have h1 := currentFactor_mul (R := ℂ) (q : ℂ) ((q ^ x : ℂˣ) : ℂ)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [← mul_pow, ← mul_pow, zpow_add_one, Units.val_mul, mul_comm ((q ^ x : ℂˣ) : ℂ), h1,
      mul_sub, mul_one, ← mul_assoc, ← map_mul, zpow_sub_one, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_left_comm, mul_inv_cancel₀ q.ne_zero, mul_one]
  have hs : PowerSeries.mk (fun n => monomialEigen C.d q m (.inl (k, n))) =
      currentFactor (q : ℂ) ((q ^ ξ k : ℂˣ) : ℂ) ^ a *
        currentFactor (q : ℂ) ((q ^ (ξ k + 2) : ℂˣ) : ℂ) ^ b := by
    refine mul_right_cancel₀ (mul_ne_zero (hD _ a) (hD _ b))
      ((monomialEigen_categoryVariables_series hd hq hsupp ha hb).trans ?_)
    rw [mul_mul_mul_comm (currentFactor (q : ℂ) _ ^ a), hcf, show ξ k + 3 = ξ k + 2 + 1 by ring, hcf,
      show ξ k + 2 - 1 = ξ k + 1 by ring, map_pow, pow_add]
    ring
  rw [hs, hz]
  exact h

/-- The monomial on top of the q-character of a simple module is dominant. -/
theorem nonneg_of_hasTopMonomial [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ¬ IsOfFinOrder q) (L : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) L]
    {m : I × ℂˣ →₀ ℤ} (hm : HasTopMonomial C q (qCharacter C q L) m) (x : I × ℂˣ) : 0 ≤ m x := by
  obtain ⟨P, hP, -, v, hv, -⟩ := exists_hasDrinfeldTuple (V := (L : Type)) hC hq L.typeOne
  obtain ⟨μ, -, htop⟩ := exists_hasTopMonomial_of_isHighestLWeightVector hC hq L hv
  rw [eq_of_hasTopMonomial hC hq hm htop, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun j _ => variablesAt_nonneg j (μ j) x

end QuantumGroup.QuantumAffine
