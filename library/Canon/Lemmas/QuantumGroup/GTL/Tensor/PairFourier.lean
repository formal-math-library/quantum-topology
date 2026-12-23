/-
The Fourier coefficients of the translates of the pairing of two logarithms.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairValue
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepWindow

/-!
# The Fourier coefficients of the pairing

The sum of the integral translates of `pairValue t t' (z + δ)` is a Fourier series in
`exp (2πiz)`, and its `n`th coefficient is `exp (2πinδ) • (-n) • (A t n * A t' (-n))`, where
`A t n = ∑ p, (2πi)^(p+1) n^p / p! • t p` is `loopSum t n`.

## Main results

* `QuantumGroup.GTL.exists_norm_pairCoeff_le`
* `QuantumGroup.GTL.periodCoeff_pairCoeff`
-/

noncomputable section

open Finset Finset.HasAntidiagonal
open scoped Real

namespace QuantumGroup.GTL

/-- The series `∑ p, (2πi)^(p+1) n^p / p! • t p`. -/
def loopSum {E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E] (t : ℕ → E) (n : ℂ) :
    E :=
  ∑' p : ℕ, ((2 * π * Complex.I) ^ (p + 1) * n ^ p / p.factorial) • t p

/-- The scalar identity behind the factorisation. -/
theorem periodTerm_mul_pairKernel (n p q : ℕ) :
    periodTerm n (p + q + 2) * pairKernel p q =
      -(n : ℂ) * (((2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial) *
        ((2 * π * Complex.I) ^ (q + 1) * (-(n : ℂ)) ^ q / q.factorial)) := by
  have hc : ((p + q + 1).choose (p + 1) : ℂ) * (p + 1).factorial * q.factorial =
      (p + q + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ p + q + 1 by omega)
    rw [show p + q + 1 - (p + 1) = q by omega] at h
    exact_mod_cast h
  have hne : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 := fun m => by exact_mod_cast m.factorial_ne_zero
  rw [periodTerm, pairKernel, show p + q + 2 - 1 = p + q + 1 by omega,
    show (-2 : ℂ) * π * Complex.I = -(2 * π * Complex.I) by ring, neg_pow (2 * π * Complex.I),
    neg_pow (n : ℂ) q]
  have hfac : ((p + 1).factorial : ℂ) = (p + 1 : ℕ) * p.factorial := by
    rw [Nat.factorial_succ]; push_cast; rfl
  rw [hfac] at hc
  field_simp [hne]
  rw [← hc]
  have hsq : ((-1 : ℂ) ^ p) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  simp only [pow_add, pow_succ]
  push_cast
  linear_combination (-((2 * π * Complex.I) ^ p * (2 * π * Complex.I) ^ q * (n : ℂ) ^ p *
    (n : ℂ) ^ q * (n : ℂ) * (-1) ^ q * (2 * π * Complex.I) ^ 2 *
    ((p : ℂ) + 1) * ((p + q + 1).choose (p + 1) : ℂ) * p.factorial * q.factorial)) * hsq

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {t t' : ℕ → R} {D r : ℝ}

/-- The coefficients of the translated pairing grow at most geometrically. -/
theorem exists_norm_pairCoeff_le (hr : 0 ≤ r) (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (δ : ℂ) :
    ∃ C ρ : ℝ, 0 ≤ ρ ∧ ∀ k, ‖pairCoeff δ t t' k‖ ≤ C * ρ ^ k := by
  set M := ‖δ‖ + 8 * r
  have hM : 0 ≤ M := by positivity
  refine ⟨8 * D ^ 2, 4 * M + 1, by positivity, fun k => ?_⟩
  match k with
  | 0 => simpa [pairCoeff] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg D)
  | 1 => rw [pairCoeff_one, norm_zero]; positivity
  | j + 2 =>
    rw [pairCoeff_eq_sum_pairDiag]
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * 2 ^ j * (4 * D ^ 2 * M ^ j))
      fun x hx => ?_).trans ?_
    · rw [mem_antidiagonal] at hx
      rw [norm_smul, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (show ((x.1 + 1 + x.2).choose x.2 : ℝ) ≤
        2 ^ (j + 1) by
          rw [← hx, show x.1 + x.2 + 1 = x.1 + 1 + x.2 by ring]
          exact_mod_cast Nat.choose_le_two_pow _ _) (by positivity))
        (norm_pairDiag_le hr ht ht' x.1) (norm_nonneg _) (by positivity)).trans ?_
      calc 2 ^ (j + 1) * ‖δ‖ ^ x.2 * (4 * D ^ 2 * (8 * r) ^ x.1)
          ≤ 2 ^ (j + 1) * M ^ x.2 * (4 * D ^ 2 * M ^ x.1) := by
            gcongr <;> simp only [M] <;> linarith [norm_nonneg δ]
        _ = 2 * 2 ^ j * (4 * D ^ 2 * M ^ j) := by rw [← hx, pow_add, pow_succ, pow_add]; ring
    · rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
      calc ((j + 1 : ℕ) : ℝ) * (2 * 2 ^ j * (4 * D ^ 2 * M ^ j))
          ≤ 2 ^ j * (2 * 2 ^ j * (4 * D ^ 2 * M ^ j)) := by
            gcongr
            exact_mod_cast (show j + 1 ≤ 2 ^ j from Nat.lt_two_pow_self)
        _ = 8 * D ^ 2 * (4 * M) ^ j := by
            rw [mul_pow, show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
            ring
        _ ≤ 8 * D ^ 2 * (4 * M + 1) ^ (j + 2) := by
            gcongr
            exact (pow_le_pow_left₀ (by positivity) (by linarith) j).trans
              (pow_le_pow_right₀ (by linarith) (by omega))

/-- The series `loopSum` converges absolutely. -/
theorem summable_norm_loopSum (ht : ∀ q, ‖t q‖ ≤ D * r ^ q) (n : ℂ) :
    Summable fun p : ℕ =>
      ‖((2 * π * Complex.I) ^ (p + 1) * n ^ p / p.factorial) • t p‖ := by
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
    ((Real.summable_pow_div_factorial (2 * π * ‖n‖ * r)).mul_left (2 * π * D))
  rw [norm_smul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    show ‖2 * (π : ℂ) * Complex.I‖ = 2 * π by simp [abs_of_pos Real.pi_pos]]
  calc (2 * π) ^ (p + 1) * ‖n‖ ^ p / p.factorial * ‖t p‖
      ≤ (2 * π) ^ (p + 1) * ‖n‖ ^ p / p.factorial * (D * r ^ p) := by gcongr; exact ht p
    _ = _ := by rw [mul_pow, mul_pow, pow_succ]; ring

variable [CompleteSpace R]

/-- **The Fourier coefficient of the translates of `pairValue t t' (· + δ)` by integers.** -/
theorem periodCoeff_pairCoeff (ht : ∀ q, ‖t q‖ ≤ D * r ^ q)
    (ht' : ∀ q, ‖t' q‖ ≤ D * r ^ q) (δ : ℂ) (n : ℕ) :
    periodCoeff (pairCoeff δ t t') n =
      Complex.exp (2 * π * Complex.I * n * δ) •
        (-(n : ℂ)) • (loopSum t n * loopSum t' (-(n : ℂ))) := by
  -- the pairing of the two series
  set a : ℕ → R := fun p => ((2 * π * Complex.I) ^ (p + 1) * (n : ℂ) ^ p / p.factorial) • t p
  set b : ℕ → R := fun q =>
    ((2 * π * Complex.I) ^ (q + 1) * (-(n : ℂ)) ^ q / q.factorial) • t' q
  have ha := summable_norm_loopSum ht (n : ℂ)
  have hb := summable_norm_loopSum ht' (-(n : ℂ))
  have hab : ∀ N : ℕ, periodTerm n (N + 2) • pairDiag t t' N =
      (-(n : ℂ)) • ∑ x ∈ antidiagonal N, a x.1 * b x.2 := fun N => by
    rw [pairDiag, smul_sum, smul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_antidiagonal] at hx
    simp only [a, b, smul_mul_smul_comm, smul_smul, ← hx, periodTerm_mul_pairKernel]
  have hA : Summable fun N => ‖∑ x ∈ antidiagonal N, a x.1 * b x.2‖ :=
    summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb
  set α : ℕ → R := fun N => periodTerm n (N + 2) • pairDiag t t' N
  set β : ℕ → R := fun e => ((2 * π * Complex.I * n * δ) ^ e / e.factorial : ℂ) • 1
  have hα : Summable fun N => ‖α N‖ := by
    simp only [α, hab, norm_smul]
    exact hA.mul_left _
  have hβ : HasSum β (Complex.exp (2 * π * Complex.I * n * δ) • 1) := by
    simpa only [β, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp (2 * π * Complex.I * n * δ)).smul_const (1 : R)
  have hβn : Summable fun e => ‖β e‖ := by
    refine Summable.of_nonneg_of_le (fun e => norm_nonneg _) (fun e => (norm_smul_le _ _).trans ?_)
      ((Real.summable_pow_div_factorial ‖2 * π * Complex.I * n * δ‖).mul_right ‖(1 : R)‖)
    rw [norm_div, norm_pow, Complex.norm_natCast]
  -- the double series by diagonals
  have hdiag : ∀ j : ℕ, periodTerm n (j + 2) • pairCoeff δ t t' (j + 2) =
      ∑ x ∈ antidiagonal j, α x.1 * β x.2 := fun j => by
    rw [pairCoeff_eq_sum_pairDiag, smul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_antidiagonal] at hx
    simp only [α, β, smul_mul_smul_comm, mul_one, smul_smul, ← hx]
    congr 1
    have hc : ((x.1 + 1 + x.2).choose x.2 : ℂ) * x.2.factorial * (x.1 + 1).factorial =
        (x.1 + x.2 + 1).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show x.2 ≤ x.1 + 1 + x.2 by omega)
      rw [show x.1 + 1 + x.2 - x.2 = x.1 + 1 by omega] at h
      rw [show x.1 + x.2 + 1 = x.1 + 1 + x.2 by ring]
      exact_mod_cast h
    have hne : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 := fun m => by exact_mod_cast m.factorial_ne_zero
    rw [periodTerm, periodTerm, show x.1 + x.2 + 2 - 1 = x.1 + x.2 + 1 by omega,
      show x.1 + 2 - 1 = x.1 + 1 by omega,
      show (-2 : ℂ) * π * Complex.I = -(2 * π * Complex.I) by ring,
      show 2 * π * Complex.I * n * δ = -(2 * π * Complex.I) * n * -δ by ring]
    generalize -(2 * (π : ℂ) * Complex.I) = P, -δ = d
    field_simp [hne]
    rw [← hc]
    ring
  have hsum : HasSum (fun j => periodTerm n (j + 2) • pairCoeff δ t t' (j + 2))
      ((∑' N, α N) * ∑' e, β e) := by
    simp only [hdiag]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hα hβn]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hα hβn).of_norm.hasSum
  have h2 : HasSum (fun k => periodTerm n k • pairCoeff δ t t' k) ((∑' N, α N) * ∑' e, β e) :=
    (hasSum_nat_add_iff' 2).1 (by simpa [sum_range_succ, pairCoeff] using hsum)
  rw [periodCoeff, h2.tsum_eq, hβ.tsum_eq, mul_smul_comm, mul_one]
  congr 1
  simp only [α, hab]
  rw [tsum_const_smul'', loopSum, loopSum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb]

end QuantumGroup.GTL
