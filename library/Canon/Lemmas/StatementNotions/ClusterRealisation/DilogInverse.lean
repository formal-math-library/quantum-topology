import Canon.Lemmas.PowerSeries.NoncommutativeDilogShift
import Mathlib.Algebra.Polynomial.Div

/-!
# The inverse of the quantum dilogarithm

The quantum dilogarithms at `q` and at `1 / q` of a noncommutative power series without constant
term are inverse to each other.

## Main results

* `StatementNotions.ClusterRealisation.dilog_inv_mul_dilog`: `Ψ_(1/q)(x) Ψ_q(x) = 1`.
-/

open Finset PowerSeries NoncommutativeDilog

namespace StatementNotions.ClusterRealisation

variable {k : Type*} [Field k] {q : k} {A : Type*} [Ring A] [Algebra k A]

/-- The products `Ψ_(1/q)(x) Ψ_q(x)` and `Ψ_(1/q)(q² x) Ψ_q(q² x)` agree. -/
theorem dilog_inv_mul_dilog_sq_smul (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1)
    {x : A⟦X⟧} (hx : constantCoeff x = 0) :
    dilog q⁻¹ (q ^ 2 • x) * dilog q (q ^ 2 • x) = dilog q⁻¹ x * dilog q x := by
  have hx' : constantCoeff (q ^ 2 • x) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      coeff_zero_eq_constantCoeff_apply, hx, smul_zero]
  have h := dilog_sq_smul (q := q⁻¹)
    (fun m hm => by simpa only [inv_pow, ne_eq, inv_eq_one] using hq m hm) hx'
  rw [smul_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_smul,
    pow_two, inv_mul_cancel_left₀ hq0] at h
  have hc : Commute (1 + q • x) (dilog q⁻¹ (q ^ 2 • x)) :=
    commute_dilog hx' ((Commute.one_left _).add_left
      (((Commute.refl x).smul_left q).smul_right (q ^ 2)))
  rw [dilog_sq_smul hq hx, ← mul_assoc, ← hc.eq, h, pow_two]

/-- The coefficients of `Ψ_(1/q)(x) Ψ_q(x)` vanish in positive degree. -/
theorem sum_dilogCoeff_inv_mul (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {m : ℕ}
    (hm : 0 < m) : ∑ p ∈ antidiagonal m, dilogCoeff q⁻¹ p.1 * dilogCoeff q p.2 = 0 := by
  have hc (r t : k) (i : ℕ) : coeff i (dilog r (t • (monomial 1 (1 : k) : k⟦X⟧))) =
      dilogCoeff r i * t ^ i := by
    rw [← LinearMap.map_smul_of_tower, smul_eq_mul, mul_one, coeff_dilog_monomial r one_pos,
      if_pos (one_dvd i), Nat.div_one, smul_eq_mul]
  have hp (t : k) : coeff m (dilog q⁻¹ (t • (monomial 1 (1 : k) : k⟦X⟧)) *
      dilog q (t • (monomial 1 (1 : k) : k⟦X⟧))) =
        t ^ m * ∑ p ∈ antidiagonal m, dilogCoeff q⁻¹ p.1 * dilogCoeff q p.2 := by
    rw [coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [hc, hc, ← mem_antidiagonal.1 hp, pow_add]
    ring
  have h1 := hp 1
  rw [one_smul, one_pow, one_mul] at h1
  have h := congrArg (coeff m) (dilog_inv_mul_dilog_sq_smul hq0 hq
    (x := (monomial 1 (1 : k) : k⟦X⟧))
    (by simp [coeff_monomial, ← coeff_zero_eq_constantCoeff_apply]))
  rw [hp, h1, ← pow_mul] at h
  exact by_contra fun h0 => hq m hm ((mul_eq_right₀ h0).1 h)

/-- The quantum dilogarithms at `q` and at `1 / q` are inverse to each other. -/
theorem dilog_inv_mul_dilog (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {x : A⟦X⟧}
    (hx : constantCoeff x = 0) : dilog q⁻¹ x * dilog q x = 1 := by
  ext n
  let P (r : k) : Polynomial k := ∑ i ∈ range (n + 1), Polynomial.monomial i (dilogCoeff r i)
  have hP (r : k) : Polynomial.aeval x (P r) = ∑ i ∈ range (n + 1), dilogCoeff r i • x ^ i := by
    simp only [P, map_sum, Polynomial.aeval_monomial, Algebra.smul_def]
  have hc (r : k) {i : ℕ} (hi : i ≤ n) : (P r).coeff i = dilogCoeff r i := by
    simp [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hi]
  obtain ⟨R, hR⟩ : Polynomial.X ^ (n + 1) ∣ P q⁻¹ * P q - 1 :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => by
      have (p) (hp : p ∈ antidiagonal d) : (P q⁻¹).coeff p.1 * (P q).coeff p.2 =
          dilogCoeff q⁻¹ p.1 * dilogCoeff q p.2 := by
        have := mem_antidiagonal.1 hp
        rw [hc q⁻¹ (by omega), hc q (by omega)]
      rw [Polynomial.coeff_sub, Polynomial.coeff_mul, sum_congr rfl this]
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp
      · rw [sum_dilogCoeff_inv_mul hq0 hq h, Polynomial.coeff_one, if_neg h.ne', sub_zero]
  rw [coeff_mul_congr (fun i hi => coeff_dilog hx (Nat.lt_succ_of_le hi))
    (fun i hi => coeff_dilog hx (Nat.lt_succ_of_le hi)), ← hP, ← hP, ← map_mul,
    eq_add_of_sub_eq hR, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_add,
    coeff_mul, sum_eq_zero, zero_add]
  intro p hp
  rw [coeff_pow_eq_zero hx (by have := mem_antidiagonal.1 hp; omega), zero_mul]

end StatementNotions.ClusterRealisation
