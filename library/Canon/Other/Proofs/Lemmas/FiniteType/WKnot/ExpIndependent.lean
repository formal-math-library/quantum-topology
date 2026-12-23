import Canon.Other.Proofs.Lemmas.FiniteType.WKnot.ExpSubst
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Exponentials with different rates are independent

The substitution of the exponential determines a Laurent polynomial, and a common exponential
factor can only be a power of the variable.
-/

namespace Canon.FiniteType.WKnot

open Finset LaurentPolynomial

/-- A combination of exponentials with different rates vanishes only if its coefficients do. -/
theorem eq_zero_of_sum_smul_exp {u : ℚ →₀ ℚ}
    (h : (u.sum fun r a => a • PowerSeries.rescale r (PowerSeries.exp ℚ)) = 0) : u = 0 := by
  ext r₀
  by_contra h0
  have hk : ∀ k : ℕ, ∑ r ∈ u.support, u r * r ^ k = 0 := fun k => by
    have e := congrArg (PowerSeries.coeff k) h
    simp only [Finsupp.sum, map_sum, map_smul, map_zero, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, smul_eq_mul, eq_ratCast, Rat.cast_id] at e
    have hf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp only [one_div, ← mul_assoc, ← sum_mul] at e
    exact (mul_eq_zero.1 e).resolve_right (inv_ne_zero hf)
  set P : Polynomial ℚ := ∏ r ∈ u.support.erase r₀, (Polynomial.X - Polynomial.C r)
  have hP : ∑ r ∈ u.support, u r * P.eval r = 0 := by
    simp only [Polynomial.eval_eq_sum_range, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    simp only [mul_left_comm (u _), ← mul_sum, hk k, mul_zero]
  rw [sum_eq_single r₀] at hP
  · refine (mul_eq_zero.1 hP).elim h0 fun e => ?_
    rw [Polynomial.eval_prod, prod_eq_zero_iff] at e
    obtain ⟨r, hr, hr'⟩ := e
    exact (mem_erase.1 hr).1 (sub_eq_zero.1 (by simpa using hr')).symm
  · intro r hr hne
    rw [Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨hne, hr⟩) (by simp), mul_zero]
  · intro hr
    simp [Finsupp.notMem_support_iff.1 hr]

theorem expSubst_eq_sum (p : LaurentPolynomial ℤ) :
    expSubst p = (Finsupp.mapDomain (fun n : ℤ => (n : ℚ))
      (p.coeff.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero)).sum
        fun r a => a • PowerSeries.rescale r (PowerSeries.exp ℚ) := by
  rw [Finsupp.sum_mapDomain_index (h := fun r a => a • PowerSeries.rescale r (PowerSeries.exp ℚ))
      (fun r => zero_smul ℚ _) (fun r a b => add_smul a b _)]
  simp [Finsupp.sum_mapRange_index, expSubst]

/-- The substitution of the exponential is injective. -/
theorem expSubst_injective : Function.Injective expSubst := by
  intro p p' h
  rw [← expSubstHom_apply, ← expSubstHom_apply, ← sub_eq_zero, ← map_sub, expSubstHom_apply,
    expSubst_eq_sum] at h
  rw [← sub_eq_zero]
  have e := eq_zero_of_sum_smul_exp h
  ext n
  have := DFunLike.congr_fun e (n : ℚ)
  rw [Finsupp.mapDomain_apply Int.cast_injective] at this
  exact_mod_cast (by simpa using this : ((p.coeff n : ℚ)) - p'.coeff n = 0)

/-- If two normalised Laurent polynomials differ at the exponential by an exponential factor,
they differ by a power of the variable. -/
theorem exists_T_of_expSubst_eq {p p' : LaurentPolynomial ℤ} (hp : p' ≠ 0) {c : ℚ}
    (h : expSubst p = PowerSeries.rescale c (PowerSeries.exp ℚ) * expSubst p') :
    ∃ k : ℤ, p = T k * p' := by
  set u := p.coeff.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero
  set v := p'.coeff.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero
  have hv : Finsupp.mapDomain (fun n : ℤ => (n : ℚ)) u =
      Finsupp.mapDomain (fun n : ℤ => (n : ℚ) + c) v := by
    rw [← sub_eq_zero]
    refine eq_zero_of_sum_smul_exp ?_
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), ← expSubst_eq_sum,
      Finsupp.sum_mapDomain_index (h := fun r a => a • PowerSeries.rescale r (PowerSeries.exp ℚ))
        (fun r => zero_smul ℚ _) (fun r a b => add_smul a b _),
      sub_eq_zero, h, expSubst]
    simp only [v, Finsupp.sum_mapRange_index, zero_smul, implies_true]
    rw [Finsupp.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [mul_smul_comm, PowerSeries.exp_mul_exp_eq_exp_add, add_comm c]
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 (fun e : p'.coeff = 0 => hp (by ext n; simp [e]))
  have hm' : Finsupp.mapDomain (fun n : ℤ => (n : ℚ)) u ((m : ℚ) + c) ≠ 0 := by
    rw [hv, Finsupp.mapDomain_apply fun a b e => by simpa using e]
    simpa [v] using hm
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 <| Finsupp.mapDomain_support <|
    Finsupp.mem_support_iff.2 hm'
  refine ⟨k - m, expSubst_injective ?_⟩
  rw [h, ← expSubstHom_apply (T _ * _), map_mul, expSubstHom_T, expSubstHom_apply]
  congr
  push_cast
  linarith

end Canon.FiniteType.WKnot
