import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansionPolynomial
import Canon.Other.Proofs.Lemmas.Combinatorics.PiecewiseQuasiPolynomial.ExponentialPolynomial

/-!
# Phase expansions of quasi-polynomial sequences

A sequence that becomes piecewise quasi-polynomial after multiplication by a power of the index
has a phase expansion in integral powers with finitely many rational phases; the expansion
terminates.

## Main results

* `Canon.exists_hasPhaseExpansion_of_mem_piecewiseQuasiPolynomial`
-/

noncomputable section

open Filter Asymptotics Finset Polynomial
open scoped Topology

namespace Canon

theorem halfPower_two_mul (x : ℤ) (k : ℕ) : halfPower (2 * x) k = (k : ℂ) ^ x := by
  rw [halfPower, Int.cast_mul, Int.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
    Real.rpow_intCast, Complex.ofReal_zpow, Complex.ofReal_natCast]

/-- A sequence which, times a power of the index, is eventually piecewise quasi-polynomial has
a phase expansion in integral powers. -/
theorem exists_hasPhaseExpansion_of_mem_piecewiseQuasiPolynomial {Z : ℕ → ℂ} {K : ℕ} {f : ℤ → ℂ}
    (hf : f ∈ piecewiseQuasiPolynomial ℤ) (h : ∀ᶠ r : ℕ in atTop, (r : ℂ) ^ K * Z r = f r) :
    ∃ (T : ℕ) (c : Fin T → UnitAddCircle) (E : ℤ) (A : Fin T → ℕ → ℂ), Function.Injective c ∧
      HasPhaseExpansion Z c (2 * E) A ∧ ∀ i l, Odd l → A i l = 0 := by
  obtain ⟨M, ζ, hM, hζ, P, hP⟩ := exists_eq_exponentialPolynomial hf
  have hcirc : ∀ i : Fin M, ∃ u : UnitAddCircle, (AddCircle.toCircle u : ℂ) = ζ ^ (i : ℕ) := by
    intro i
    obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = ζ ^ (i : ℕ) :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 (by rw [norm_pow, hζ.norm'_eq_one hM.ne', one_pow])⟩, rfl⟩
    exact ⟨(AddCircle.homeomorphCircle one_ne_zero).symm z, by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply, hz]⟩
  choose c hc using hcirc
  set d := univ.sup fun i : Fin M => (P i).natDegree
  -- the coefficient of `r ^ m` is the term of index `2 (d - m)`
  set A : Fin M → ℕ → ℂ := fun i l =>
    ∑ m ∈ range (d + 1), if l = 2 * (d - m) then (P i).coeff m else 0
  have hodd : ∀ i l, Odd l → A i l = 0 := fun i l hl => sum_eq_zero fun m _ =>
    if_neg fun e => Nat.not_odd_iff_even.2 (e ▸ even_two_mul _) hl
  suffices hexp : HasPhaseExpansion Z c (2 * ((d : ℤ) - K)) A by
    obtain ⟨T, c', B, hc', hB, hBodd⟩ := hexp.exists_injective hodd
    exact ⟨T, c', _, B, hc', hB, hBodd⟩
  intro N
  set D : ℤ := 2 * ((d : ℤ) - K) with hD
  have hexact : ∀ᶠ r : ℕ in atTop, Z r - phasePartialSum c D A N r =
      ∑ i, (AddCircle.toCircle (r • c i) : ℂ) *
        ∑ l ∈ Ico N (N + (2 * d + 1)), A i l * halfPower (D - l) r := by
    filter_upwards [h, hP, eventually_gt_atTop 0] with r h1 h2 hr
    have hrz : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    have hterm : ∀ i : Fin M, ∑ l ∈ range (N + (2 * d + 1)), A i l * halfPower (D - l) r =
        ((r : ℂ) ^ K)⁻¹ * (P i).eval (r : ℂ) := by
      intro i
      simp only [A, sum_mul, ite_mul, zero_mul]
      rw [sum_comm, eval_eq_sum_range' (Nat.lt_succ_of_le
        (le_sup (f := fun i : Fin M => (P i).natDegree) (mem_univ i))), mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [sum_ite_eq', if_pos (by simp only [mem_range] at hm ⊢; omega)]
      have e : D - ((2 * (d - m) : ℕ) : ℤ) = 2 * ((m : ℤ) - K) := by
        simp only [mem_range] at hm
        rw [hD, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [e, halfPower_two_mul, zpow_sub₀ hrz, zpow_natCast, zpow_natCast]
      field_simp
    have hZ : Z r = ∑ i, (AddCircle.toCircle (r • c i) : ℂ) *
        ∑ l ∈ range (N + (2 * d + 1)), A i l * halfPower (D - l) r := by
      have hsum : ∑ i ∈ range M, (ζ ^ i) ^ r * (P i).eval (r : ℂ) =
          ∑ i : Fin M, (AddCircle.toCircle (r • c i) : ℂ) * (P i).eval (r : ℂ) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (ζ ^ i) ^ r * (P i).eval (r : ℂ))]
        exact sum_congr rfl fun i _ => by
          rw [AddCircle.toCircle_nsmul, Circle.coe_pow, hc]
      simp only [hterm, mul_left_comm _ ((r : ℂ) ^ K)⁻¹, ← mul_sum]
      rw [← hsum, ← h2, ← h1, inv_mul_cancel_left₀ (pow_ne_zero _ hrz)]
    rw [hZ, phasePartialSum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← sum_range_add_sum_Ico _ (Nat.le_add_right N (2 * d + 1)), add_sub_cancel_left]
  refine IsBigO.congr' ?_ (EventuallyEq.symm hexact) EventuallyEq.rfl
  exact IsBigO.fun_sum fun i _ => (isBigO_phase_mul _ _).trans <| IsBigO.fun_sum fun l hl =>
    (isBigO_halfPower (by simp only [mem_Ico] at hl; omega)).const_mul_left _

end Canon

end
