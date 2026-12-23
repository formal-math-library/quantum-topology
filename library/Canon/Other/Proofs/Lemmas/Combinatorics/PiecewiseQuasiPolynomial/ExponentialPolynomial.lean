import Canon.Other.Proofs.Lemmas.Combinatorics.PiecewiseQuasiPolynomial
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Piecewise quasi-polynomial sequences and root of unity sums

In one variable a piecewise quasi-polynomial function is eventually an exponential polynomial
whose bases are roots of unity. The reciprocal of `1 - z` at an `r`th root of unity is the
sawtooth sum `-(1/r) ∑ j (j - (r - 1)/2) z ^ j`, which turns trigonometric sums with sine
denominators into weighted counts of lattice points.

## Main results

* `Canon.exists_eq_exponentialPolynomial`
* `Canon.sum_sawtooth_mul_pow`
-/

noncomputable section

open Filter Polynomial

namespace Canon

/-- On large natural numbers a piecewise quasi-polynomial function agrees with a polynomial on
each residue class of some positive modulus. -/
theorem exists_eq_eval_residue {f : ℤ → ℂ} (hf : f ∈ piecewiseQuasiPolynomial ℤ) :
    ∃ M : ℕ, 0 < M ∧ ∃ P : ℕ → ℂ[X],
      ∀ᶠ r : ℕ in atTop, f r = (P (r % M)).eval (r : ℂ) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    have hL : ∀ (L : ℤ →ᵃ[ℤ] ℤ) (r : ℤ), L r = L.linear 1 * r + L 0 := fun L r => by
      rw [congrFun L.decomp r, Pi.add_apply, mul_comm, ← smul_eq_mul, ← map_zsmul, smul_eq_mul,
        mul_one]
    rcases hg with (⟨L, rfl⟩ | ⟨L, rfl⟩) | ⟨M, L, hM, rfl⟩
    · refine ⟨1, one_pos, fun _ => C (L.linear 1 : ℂ) * X + C (L 0 : ℂ), .of_forall fun r => ?_⟩
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [hL L r]
      push_cast
      ring
    · refine ⟨1, one_pos, fun _ => C (if 0 < L.linear 1 ∨ L.linear 1 = 0 ∧ 0 ≤ L 0 then 1 else 0),
        ?_⟩
      filter_upwards [eventually_gt_atTop (L 0).natAbs] with r hr
      rw [eval_C]
      refine if_congr ?_ rfl rfl
      rw [hL L r]
      rcases lt_trichotomy (L.linear 1) 0 with h | h | h
      · refine iff_of_false ?_ (by omega)
        have : L.linear 1 * r ≤ -(r : ℤ) := by nlinarith
        omega
      · simp [h]
      · refine iff_of_true ?_ (Or.inl h)
        have : (r : ℤ) ≤ L.linear 1 * r := by nlinarith
        omega
    · refine ⟨M.natAbs, by omega, fun ρ => C (if M ∣ L (ρ : ℤ) then 1 else 0),
        .of_forall fun r => ?_⟩
      rw [eval_C]
      refine if_congr ?_ rfl rfl
      have e : (r : ℤ) = M * (r / M.natAbs : ℕ) + (r % M.natAbs : ℕ) := by
        conv_lhs => rw [← Nat.div_add_mod r M.natAbs]
        push_cast
        rw [abs_of_pos hM]
      rw [hL L r, hL L ((r % M.natAbs : ℕ) : ℤ), e, mul_add, add_assoc,
        dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)]
  | algebraMap c => exact ⟨1, one_pos, fun _ => C c, .of_forall fun r => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨M, hM, P, hP⟩ := hf
    obtain ⟨N, hN, Q, hQ⟩ := hg
    refine ⟨M * N, by positivity, fun ρ => P (ρ % M) + Q (ρ % N), ?_⟩
    filter_upwards [hP, hQ] with r h1 h2
    simp [h1, h2, Nat.mod_mod_of_dvd _ (dvd_mul_right M N), Nat.mod_mod_of_dvd _ (dvd_mul_left N M)]
  | mul f g _ _ hf hg =>
    obtain ⟨M, hM, P, hP⟩ := hf
    obtain ⟨N, hN, Q, hQ⟩ := hg
    refine ⟨M * N, by positivity, fun ρ => P (ρ % M) * Q (ρ % N), ?_⟩
    filter_upwards [hP, hQ] with r h1 h2
    simp [h1, h2, Nat.mod_mod_of_dvd _ (dvd_mul_right M N), Nat.mod_mod_of_dvd _ (dvd_mul_left N M)]

/-- A piecewise quasi-polynomial function of one variable is eventually a sum of polynomials
times the powers of the roots of unity of some order `M`. -/
theorem exists_eq_exponentialPolynomial {f : ℤ → ℂ} (hf : f ∈ piecewiseQuasiPolynomial ℤ) :
    ∃ (M : ℕ) (ζ : ℂ), 0 < M ∧ IsPrimitiveRoot ζ M ∧ ∃ P : ℕ → ℂ[X],
      ∀ᶠ r : ℕ in atTop, f r = ∑ i ∈ Finset.range M, (ζ ^ i) ^ r * (P i).eval (r : ℂ) := by
  obtain ⟨M, hM, P, hP⟩ := exists_eq_eval_residue hf
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  generalize Complex.exp (2 * Real.pi * Complex.I / M) = ζ at hζ
  have h0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  refine ⟨M, ζ, hM, hζ,
    fun i => C (M : ℂ)⁻¹ * ∑ ρ ∈ Finset.range M, C (((ζ ^ i) ^ ρ)⁻¹) * P ρ, ?_⟩
  filter_upwards [hP] with r hr
  have key : ∀ ρ ∈ Finset.range M, ∑ i ∈ Finset.range M, (ζ ^ i) ^ r * ((ζ ^ i) ^ ρ)⁻¹ =
      if ρ = r % M then (M : ℂ) else 0 := by
    intro ρ hρ
    have e : ∀ i : ℕ, (ζ ^ i) ^ r * ((ζ ^ i) ^ ρ)⁻¹ = (ζ ^ r * (ζ ^ ρ)⁻¹) ^ i := fun i => by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm i r,
        mul_comm i ρ]
    have hmod : ζ ^ r = ζ ^ (r % M) := by
      conv_lhs => rw [← Nat.div_add_mod r M, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    simp only [e]
    split_ifs with h
    · simp [hmod, h, h0]
    · have hne : ζ ^ r * (ζ ^ ρ)⁻¹ ≠ 1 := fun h1 => h
        (hζ.pow_inj (Finset.mem_range.1 hρ) (Nat.mod_lt _ hM)
          (hmod ▸ ((mul_inv_eq_one₀ (pow_ne_zero _ h0)).1 h1).symm))
      have h1 : (ζ ^ r * (ζ ^ ρ)⁻¹) ^ M = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r, mul_comm ρ, pow_mul, pow_mul,
          hζ.pow_eq_one]
        simp
      rw [geom_sum_eq hne, h1]
      simp
  symm
  calc ∑ i ∈ Finset.range M, (ζ ^ i) ^ r *
        (C (M : ℂ)⁻¹ * ∑ ρ ∈ Finset.range M, C (((ζ ^ i) ^ ρ)⁻¹) * P ρ).eval (r : ℂ)
      = (M : ℂ)⁻¹ * ∑ ρ ∈ Finset.range M,
          (∑ i ∈ Finset.range M, (ζ ^ i) ^ r * ((ζ ^ i) ^ ρ)⁻¹) * (P ρ).eval (r : ℂ) := by
        simp only [eval_mul, eval_C, eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = (M : ℂ)⁻¹ * ((M : ℂ) * (P (r % M)).eval (r : ℂ)) := by
        rw [Finset.sum_congr rfl fun ρ hρ => by rw [key ρ hρ]]
        simp [Nat.mod_lt _ hM]
    _ = f r := by rw [hr, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_mul]

/-- At an `r`th root of unity the sawtooth sum is `-r / (1 - z)`, and zero at `z = 1`, where
division by zero gives zero. -/
theorem sum_sawtooth_mul_pow {r : ℕ} {z : ℂ} (hz : z ^ r = 1) :
    ∑ j ∈ Finset.range r, ((j : ℂ) - ((r : ℂ) - 1) / 2) * z ^ j = -(r : ℂ) / (1 - z) := by
  by_cases h : z = 1
  · subst h
    have : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j : ℂ) = n * ((n : ℂ) - 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        push_cast
        linear_combination ih
    simp only [one_pow, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sub_self, div_zero]
    linear_combination (1 / 2 : ℂ) * this r
  · have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hg : ∑ j ∈ Finset.range r, z ^ j = 0 := by rw [geom_sum_eq h, hz]; simp
    have : ∀ n : ℕ, (∑ j ∈ Finset.range n, (j : ℂ) * z ^ j) * (1 - z) =
        (∑ j ∈ Finset.range n, z ^ j) * z - n * z ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
        push_cast
        linear_combination ih
    rw [eq_div_iff h1]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hg, mul_zero, sub_zero,
      this r, hz]
    ring

end Canon
