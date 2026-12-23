/-
The quadratic Gauss sum shifted by half the modulus, and the sum which linearises a square.
-/
import Canon.Lemmas.GaussSum.ChirpSumValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Shifted quadratic Gauss sums

The terms `exp(πi (2t + L)² / 4L)` have period `L` in `t`, whatever the parity of `L`, so their
sum over a period may be shifted by any integer and `exp(-πi s² / L)` becomes a sum of exponents
linear in `s`.  That sum is `√L exp(πi/4)`.

## Main results

* `FarTopology.ConformalBlocks.Skein.shiftedSum_eq`: the value.
* `FarTopology.ConformalBlocks.Skein.sum_exp_linear`: the linearisation.
* `FarTopology.ConformalBlocks.Skein.sum_exp_quadratic_blocks`: a quadratic sum over `N` blocks.
-/

open Complex Finset

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- The sum of a periodic function over a period does not depend on where it starts. -/
theorem sum_range_add_of_periodic (g : ℤ → ℂ) (L : ℕ) (hg : ∀ t, g (t + L) = g t) (s : ℤ) :
    ∑ t ∈ range L, g (t + s) = ∑ t ∈ range L, g t := by
  have step : ∀ s : ℤ, ∑ t ∈ range L, g (t + (s + 1)) = ∑ t ∈ range L, g (t + s) := fun s => by
    have h1 := sum_range_succ (fun t : ℕ => g (t + s)) L
    have h2 := sum_range_succ' (fun t : ℕ => g (t + s)) L
    rw [h1] at h2
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one] at h2
    rw [add_comm (L : ℤ) s, hg s, add_left_inj] at h2
    rw [h2]
    exact sum_congr rfl fun t _ => congrArg g (by ring)
  induction s with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih => rw [← step, ← ih]; simp

/-- The term `exp(πi (2t + L)² / 4L)`. -/
def shiftedTerm (L : ℕ) (t : ℤ) : ℂ :=
  cexp (Real.pi * I * (2 * (t : ℂ) + L) ^ 2 / (4 * L))

/-- The sum of the shifted terms over a period. -/
def shiftedSum (L : ℕ) : ℂ :=
  ∑ t ∈ range L, shiftedTerm L t

/-- The shifted term has period `L`. -/
theorem shiftedTerm_add (L : ℕ) (t : ℤ) : shiftedTerm L (t + L) = shiftedTerm L t := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have h : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  refine exp_eq_exp_iff_exists_int.2 ⟨t + L, ?_⟩
  push_cast
  field_simp
  ring

/-- The phase of a square at modulus `4L`. -/
def quarterPhase (L : ℕ) (x : ℤ) : ℂ :=
  cexp (Real.pi * I * (x : ℂ) ^ 2 / (4 * L))

/-- Twice the shifted sum is the conjugate chirp sum of modulus `4L`. -/
theorem two_mul_shiftedSum {L : ℕ} (hL : 0 < L) :
    2 * shiftedSum L = starRingEnd ℂ (GaussSum.chirpSum (4 * L)) := by
  have h : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hc : starRingEnd ℂ (GaussSum.chirpSum (4 * L)) =
      ∑ x ∈ range (4 * L), quarterPhase L x := by
    rw [GaussSum.chirpSum, map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [GaussSum.chirp, quarterPhase, ← exp_conj]
    simp only [map_neg, map_div₀, map_mul, map_pow, conj_ofReal, conj_I, map_natCast,
      Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast, map_ofNat]
    congr 1
    ring
  have hper : ∀ x : ℤ, quarterPhase L (x + ((4 * L : ℕ) : ℤ)) = quarterPhase L x := fun x => by
    refine exp_eq_exp_iff_exists_int.2 ⟨x + 2 * L, ?_⟩
    push_cast
    field_simp
    ring
  rw [hc, ← sum_range_add_of_periodic _ (4 * L) hper L, show 4 * L = 2 * L + 2 * L by ring,
    sum_range_add, ← sum_add_distrib]
  have hhalf : ∀ t : ℕ, quarterPhase L (((2 * L + t : ℕ) : ℤ) + L) =
      (-1) ^ t * quarterPhase L (t + L) := fun t => by
    have e : ((-1 : ℂ) ^ t) = cexp (t * (Real.pi * I)) := by rw [exp_nat_mul, exp_pi_mul_I]
    rw [e, quarterPhase, quarterPhase, ← exp_add]
    refine exp_eq_exp_iff_exists_int.2 ⟨L, ?_⟩
    push_cast
    field_simp
    ring
  simp only [hhalf]
  have hpair : ∀ m : ℕ, (∑ x ∈ range (2 * m), ((-1 : ℂ) ^ x + 1) * quarterPhase L (x + L)) =
      ∑ t ∈ range m, 2 * quarterPhase L (2 * t + L) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      simp only [pow_succ, pow_mul]
      push_cast
      ring
  rw [sum_congr rfl fun x _ => show quarterPhase L ((x : ℕ) + L) +
      (-1 : ℂ) ^ x * quarterPhase L (x + L) = ((-1) ^ x + 1) * quarterPhase L (x + L) by ring,
    hpair L, shiftedSum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [shiftedTerm, quarterPhase]
  push_cast
  rfl

/-- **The shifted Gauss sum is `√L exp(πi/4)`.** -/
theorem shiftedSum_eq {L : ℕ} (hL : 0 < L) :
    shiftedSum L = (√(L : ℝ) : ℂ) * cexp (Real.pi * I / 4) := by
  have h := two_mul_shiftedSum hL
  rw [GaussSum.chirpSum_eq_sqrt_mul ⟨2 * L, by ring⟩ (by omega), map_mul, conj_ofReal,
    ← exp_conj, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    show √((4 : ℕ) : ℝ) = 2 by rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    at h
  simp only [map_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat, mul_neg, neg_div,
    neg_neg, ofReal_mul, ofReal_ofNat] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The shifted sum does not vanish. -/
theorem shiftedSum_ne_zero {L : ℕ} (hL : 0 < L) : shiftedSum L ≠ 0 := by
  rw [shiftedSum_eq hL]
  exact mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 hL))) (exp_ne_zero _)

/-- **Linearisation of a square.**  The exponents `(2t + L)² / 4L + (2t + L) s / L` give
`exp(-πi s² / L)` times the shifted sum. -/
theorem sum_exp_linear {L : ℕ} (hL : 0 < L) (s : ℤ) :
    ∑ t ∈ range L, shiftedTerm L t * cexp (Real.pi * I * (2 * (t : ℂ) + L) * s / L) =
      cexp (-(Real.pi * I * (s : ℂ) ^ 2 / L)) * shiftedSum L := by
  have h : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  rw [shiftedSum, ← sum_range_add_of_periodic _ L (shiftedTerm_add L) s, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [shiftedTerm, shiftedTerm, ← exp_add, ← exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **A quadratic sum over `N` blocks of length `κ`.**  It vanishes unless `N` divides the linear
parameter `t`, and is then `N` times the shifted sum with a phase. -/
theorem sum_exp_quadratic_blocks {N κ : ℕ} (hN : 0 < N) (hκ : 0 < κ) (t : ℤ) :
    ∑ a : Fin κ × Fin N, cexp (Real.pi * I *
        ((N : ℂ) * ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ) ^ 2 +
          (2 * (t : ℂ) + N * κ) * ((a.1 : ℕ) + κ * (a.2 : ℕ) : ℂ)) / (N * κ)) =
      if (N : ℤ) ∣ t then (N : ℂ) * shiftedSum κ *
        cexp (-(Real.pi * I * (2 * (t : ℂ) / N + κ) ^ 2 / (4 * κ))) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hκ' : (κ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hκ.ne'
  set r : ℂ := cexp (2 * Real.pi * I * (t + (N : ℤ) * κ : ℤ) / N) with hr
  have hrN : r ^ N = 1 := by
    rw [hr, ← exp_nat_mul, exp_eq_one_iff]
    exact ⟨t + N * κ, by push_cast; field_simp⟩
  have hterm : ∀ a : Fin κ, ∀ j : Fin N, cexp (Real.pi * I *
        ((N : ℂ) * ((a : ℕ) + κ * (j : ℕ) : ℂ) ^ 2 +
          (2 * (t : ℂ) + N * κ) * ((a : ℕ) + κ * (j : ℕ) : ℂ)) / (N * κ)) =
      cexp (Real.pi * I * ((a : ℕ) ^ 2 + (2 * (t : ℂ) / N + κ) * (a : ℕ)) / κ) *
        r ^ (j : ℕ) := fun a j => by
    rw [hr, ← exp_nat_mul, ← exp_add]
    obtain ⟨e, he⟩ := Int.even_mul_succ_self ((j : ℕ) - 1 : ℤ)
    have he' : ((j : ℕ) : ℂ) ^ 2 - (j : ℕ) = 2 * (e : ℂ) := by
      have h := congrArg (fun z : ℤ => (z : ℂ)) he
      push_cast at h
      linear_combination h
    refine exp_eq_exp_iff_exists_int.2 ⟨(a : ℕ) * (j : ℕ) + κ * e, ?_⟩
    push_cast
    field_simp
    linear_combination (N : ℂ) * κ ^ 2 * he'
  rw [Fintype.sum_prod_type]
  simp only [hterm, ← mul_sum, ← sum_mul]
  rw [Fin.sum_univ_eq_sum_range fun j => r ^ j]
  split_ifs with hd
  · obtain ⟨u, rfl⟩ := hd
    have h1 : r = 1 := by
      rw [hr, exp_eq_one_iff]
      exact ⟨u + κ, by push_cast; field_simp⟩
    rw [h1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [shiftedSum, ← sum_range_add_of_periodic _ κ (shiftedTerm_add κ) u, mul_sum, sum_mul,
      sum_mul, Fin.sum_univ_eq_sum_range
        fun a => cexp (Real.pi * I * ((a : ℕ) ^ 2 + (2 * ((N * u : ℤ) : ℂ) / N + κ) * a) / κ) * N]
    refine sum_congr rfl fun a _ => ?_
    rw [shiftedTerm, mul_assoc (N : ℂ), ← exp_add, mul_comm _ (N : ℂ)]
    congr 2
    push_cast
    field_simp
    ring
  · have h1 : r ≠ 1 := fun h => hd <| by
      rw [hr, exp_eq_one_iff] at h
      obtain ⟨m, hm⟩ := h
      refine ⟨m - κ, ?_⟩
      have hp : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
      have h2 : ((t : ℂ) + N * κ) = N * m := by
        push_cast at hm
        field_simp at hm
        linear_combination hm
      have h3 : t + (N : ℤ) * κ = N * m := by exact_mod_cast h2
      linear_combination h3
    rw [geom_sum_eq h1, hrN, sub_self, zero_div, mul_zero]

end FarTopology.ConformalBlocks.Skein

end
