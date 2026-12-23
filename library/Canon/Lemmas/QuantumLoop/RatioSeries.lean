/-
Exponentials that are products of ratios of linear factors, and the recurrence of their
coefficients.
-/
import Canon.Lemmas.QuantumLoop.Exponential
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Exponentials that are ratios of polynomials

The exponential of `∑ ρ ^ m (1 - c ^ m) / m u ^ m` is `(1 - c ρ u) / (1 - ρ u)`, and exponentials of
sums are products.  For the two expansions of one ratio of polynomials of the same degree the
difference of the coefficient sequences satisfies the recurrence of the denominator.

## Main statements

* `QuantumLoop.coeff_prod_ratio`: products of ratios as exponentials.
* `QuantumLoop.sum_coeff_mul_sub_eq_zero`: the recurrence.
-/

namespace QuantumLoop

open PowerSeries

variable {K : Type*} [Field K]

/-- The geometric series inverts `1 - a u`. -/
theorem one_sub_C_mul_X_mul_mk_pow (a : K) :
    ((1 : K⟦X⟧) - C a * X) * mk (fun n => a ^ n) = 1 := by
  ext n
  rcases n with _ | n <;> simp [sub_mul, mul_assoc, coeff_succ_X_mul, pow_succ']

/-- The Euler derivative is additive. -/
theorem euler_sub (S T : K⟦X⟧) : euler (S - T) = euler S - euler T := by
  ext n; simp [euler, mul_sub]

/-- The Euler derivative of a constant. -/
theorem euler_C (a : K) : euler (C a : K⟦X⟧) = 0 := by
  ext n; rcases n with _ | n <;> simp [euler, coeff_C]

/-- The Euler derivative of one. -/
theorem euler_one : euler (1 : K⟦X⟧) = 0 := by
  rw [← map_one (C : K →+* K⟦X⟧), euler_C]

/-- The Euler derivative of the variable. -/
theorem euler_X : euler (X : K⟦X⟧) = X := by
  ext n; by_cases h : n = 1 <;> simp [euler, coeff_X, h]

/-- The Euler derivative of a ratio of two linear factors. -/
theorem euler_ratio (ρ c : K) :
    euler ((1 - C (c * ρ) * X) * mk fun n => ρ ^ n) =
      (mk fun m => ρ ^ m * (1 - c ^ m)) * ((1 - C (c * ρ) * X) * mk fun n => ρ ^ n) := by
  have hd : ∀ a : K, euler ((1 : K⟦X⟧) - C a * X) = -(C a * X) := fun a => by
    rw [euler_sub, euler_mul, euler_C, euler_X, zero_mul, zero_add, euler_one, zero_sub]
  set g : K⟦X⟧ := mk fun n => ρ ^ n
  set gc : K⟦X⟧ := mk fun n => (c * ρ) ^ n
  have hg : (1 - C ρ * X) * g = 1 := one_sub_C_mul_X_mul_mk_pow ρ
  have hgc : (1 - C (c * ρ) * X) * gc = 1 := one_sub_C_mul_X_mul_mk_pow _
  have hsum : (mk fun m => ρ ^ m * (1 - c ^ m)) = g - gc := by
    ext m; simp [g, gc, mul_pow]; ring
  have he : euler g = C ρ * X * g * g := by
    have h := congrArg euler hg
    rw [euler_mul, hd, euler_one] at h
    linear_combination g * h - euler g * hg
  rw [euler_mul, hd, he, hsum]
  linear_combination (-((1 - C (c * ρ) * X) * g)) * hg + g * hgc

/-- The Euler derivative of a product of series with known logarithmic derivatives. -/
theorem euler_prod {ι : Type*} (s : Finset ι) (R L : ι → K⟦X⟧)
    (h : ∀ j ∈ s, euler (R j) = L j * R j) :
    euler (∏ j ∈ s, R j) = (∑ j ∈ s, L j) * ∏ j ∈ s, R j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euler_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, euler_mul, h a (Finset.mem_insert_self a s),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]
    ring

variable [CharZero K]

/-- The exponential is the solution of its differential equation with constant term one. -/
theorem coeff_eq_expCoeff_of_euler {G D : K⟦X⟧} (h0 : coeff 0 G = 0) (h1 : coeff 0 D = 1)
    (h : euler D = euler G * D) (s : ℕ) : coeff s D = expCoeff K G s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases s with _ | s
    · simp [expCoeff, h1]
    · have hs := congrArg (coeff (s + 1)) h
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hs
      simp only [euler, coeff_mk, h0, nsmul_eq_mul, mul_zero, zero_mul, add_zero] at hs
      have hr := natCast_smul_expCoeff (K := K) (A := K) h0 (fun i j => mul_comm _ _) (s + 1)
      simp only [smul_eq_mul] at hr
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 s.succ_ne_zero : ((s + 1 : ℕ) : K) ≠ 0) ?_
      rw [hs, hr]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [show s + 1 - (t + 1) = s - t by omega, show s + 1 - 1 - t = s - t by omega,
        ih (s - t) (by omega)]
      ring

/-- **Products of ratios of linear factors are exponentials.** -/
theorem coeff_prod_ratio {ι : Type*} [Fintype ι] {G : K⟦X⟧} (ρ : ι → K) (c : K)
    (h0 : coeff 0 G = 0)
    (hG : ∀ m : ℕ, (m : K) * coeff m G = ∑ j, ρ j ^ m * (1 - c ^ m)) (n : ℕ) :
    coeff n (∏ j, ((1 - C (c * ρ j) * X) * mk fun n => ρ j ^ n)) = expCoeff K G n := by
  refine coeff_eq_expCoeff_of_euler h0 ?_ ?_ n
  · simp [map_prod]
  · rw [euler_prod _ _ _ fun j _ => euler_ratio (ρ j) c]
    congr 1
    ext m
    simp [euler, hG]

section Recurrence

variable {R : Type*} [CommRing R]

/-- The window of width `d + 1` of a series against a polynomial of degree at most `d`. -/
theorem sum_coeff_mul_window {Q : Polynomial R} {d : ℕ} (hd : Q.natDegree ≤ d) (S : R⟦X⟧) (m : ℤ) :
    ∑ a ∈ Finset.range (d + 1),
        Q.coeff a * (if (a : ℤ) ≤ m then coeff (m - a).toNat S else 0) =
      if 0 ≤ m then coeff m.toNat ((Q : R⟦X⟧) * S) else 0 := by
  split_ifs with hm
  · lift m to ℕ using hm
    rw [Int.toNat_natCast, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc _ = ∑ a ∈ Finset.range (d + m + 1),
          Q.coeff a * if (a : ℤ) ≤ (m : ℤ) then coeff ((m : ℤ) - a).toNat S else 0 := by
          refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun a _ ha => ?_
          rw [Finset.mem_range] at ha
          rw [Q.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      _ = ∑ a ∈ Finset.range (m + 1),
          Q.coeff a * if (a : ℤ) ≤ (m : ℤ) then coeff ((m : ℤ) - a).toNat S else 0 := by
          refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun a _ ha => ?_).symm
          rw [Finset.mem_range] at ha
          rw [if_neg (by omega), mul_zero]
      _ = _ := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_range] at ha
          rw [if_pos (by omega), Polynomial.coeff_coe, show ((m : ℤ) - a).toNat = m - a by omega]
  · exact Finset.sum_eq_zero fun a _ => by rw [if_neg (by omega), mul_zero]

/-- **The recurrence of the two expansions of one ratio.** -/
theorem sum_coeff_mul_sub_eq_zero {Q N : Polynomial R} (hdeg : N.natDegree = Q.natDegree)
    {Ψp Ψm : R⟦X⟧} (hp : Ψp * (Q : R⟦X⟧) = (N : R⟦X⟧))
    (hm : Ψm * (Q.reverse : R⟦X⟧) = (N.reverse : R⟦X⟧)) (n : ℤ) :
    ∑ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a *
      ((if (a : ℤ) ≤ n then coeff (n - a).toNat Ψp else 0) -
        if n ≤ a then coeff ((a : ℤ) - n).toNat Ψm else 0) = 0 := by
  set d := Q.natDegree
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [sum_coeff_mul_window le_rfl, mul_comm, hp, sub_eq_zero,
    ← Finset.sum_range_reflect (fun a => Q.coeff a *
      if n ≤ (a : ℤ) then coeff ((a : ℤ) - n).toNat Ψm else 0)]
  rw [Finset.sum_congr rfl (g := fun a => Q.reverse.coeff a *
      if (a : ℤ) ≤ d - n then coeff ((d - n) - a : ℤ).toNat Ψm else 0) fun a ha => ?_]
  · rw [sum_coeff_mul_window (Q.reverse_natDegree_le), mul_comm, hm]
    simp only [Polynomial.coeff_coe, Polynomial.coeff_reverse, hdeg]
    split_ifs with h1 h2 h2
    · rw [Polynomial.revAt_le (by omega)]; congr 1; omega
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · rfl
  · rw [Finset.mem_range] at ha
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega),
      show d + 1 - 1 - a = d - a by omega]
    congr 1
    rw [Nat.cast_sub (show a ≤ d by omega)]
    split_ifs <;> first | rfl | omega | (congr 2; omega)

end Recurrence

end QuantumLoop
