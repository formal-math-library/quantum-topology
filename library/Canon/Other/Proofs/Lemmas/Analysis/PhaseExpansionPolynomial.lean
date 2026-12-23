import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansion
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Phase expansions in integral powers as exponential polynomials

A phase expansion of even degree without odd terms is, after multiplication by a power of the
index, an exponential polynomial up to a sequence tending to zero, every coefficient of the
expansion being a coefficient of one of these polynomials.

## Main results

* `Canon.HasPhaseExpansion.exists_polynomial`
-/

noncomputable section

open Filter Asymptotics Finset Polynomial
open scoped Topology

namespace Canon

variable {ι : Type*} [Fintype ι] {Z : ℕ → ℂ} {c : ι → UnitAddCircle} {E : ℤ} {A : ι → ℕ → ℂ}

/-- The expansion up to the term of order `2 l` as an exponential polynomial. -/
theorem HasPhaseExpansion.exists_polynomial (h : HasPhaseExpansion Z c (2 * E) A)
    (hodd : ∀ i l, Odd l → A i l = 0) (l : ℕ) :
    ∃ (K : ℕ) (P : ι → ℂ[X]),
      Tendsto (fun r : ℕ => (r : ℂ) ^ K * Z r -
        ∑ i, (AddCircle.toCircle (c i) : ℂ) ^ r * (P i).eval (r : ℂ)) atTop (𝓝 0) ∧
      ∀ i, P i = 0 → A i (2 * l) = 0 := by
  -- terms of index `2 m` with `m < M` have the power `K + E - m ≥ 0`, the error tends to zero
  obtain ⟨K, M, hlM, hM⟩ : ∃ K M : ℕ, l < M ∧ (M : ℤ) = K + E + 1 := by
    refine ⟨(l - E).toNat, ((l - E).toNat + E + 1).toNat, ?_, ?_⟩ <;> omega
  refine ⟨K, fun i => ∑ m ∈ range M, C (A i (2 * m)) * X ^ (M - 1 - m), ?_, fun i hi => ?_⟩
  · have hb : (fun r : ℕ => (r : ℂ) ^ K * (Z r - phasePartialSum c (2 * E) A (2 * M) r))
        =O[atTop] halfPower (-2) := by
      refine IsBigO.congr' (((isBigO_refl (halfPower (2 * (K : ℤ))) atTop).mul (h (2 * M))).trans
        ((isBigO_halfPower_mul _ _).trans (isBigO_halfPower (by omega)))) ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [halfPower, show (((2 * (K : ℤ) : ℤ) : ℝ) / 2) = (K : ℕ) by push_cast; ring,
        Real.rpow_natCast]
      push_cast
      rfl
    have ht : Tendsto (halfPower (-2)) atTop (𝓝 0) := by
      refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [halfPower, show (((-2 : ℤ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
      push_cast
      rfl
    refine (hb.trans_tendsto ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [mul_sub, sub_right_inj, phasePartialSum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hc : ((AddCircle.toCircle (c i) : ℂ)) ^ r = (AddCircle.toCircle (r • c i) : ℂ) := by
      rw [AddCircle.toCircle_nsmul, Circle.coe_pow]
    rw [hc, mul_left_comm]
    congr 1
    rw [eval_finsetSum, mul_sum]
    have e : ∑ j ∈ range (2 * M), (r : ℂ) ^ K * (A i j * halfPower (2 * E - j) r) =
        ∑ m ∈ range M, (r : ℂ) ^ K * (A i (2 * m) * halfPower (2 * E - (2 * m : ℕ)) r) := by
      rw [← sum_filter_of_ne (p := Even) (fun j _ hj => not_not.1 fun ho => hj (by
        rw [hodd i j (Nat.not_even_iff_odd.1 ho), zero_mul, mul_zero]))]
      refine (sum_nbij' (fun m => 2 * m) (fun j => j / 2) ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro m hm
        simp only [mem_filter, mem_range] at hm ⊢
        exact ⟨by omega, even_two_mul m⟩
      · intro j hj
        simp only [mem_filter, mem_range] at hj ⊢
        omega
      · intro m _; omega
      · intro j hj
        exact Nat.two_mul_div_two_of_even (mem_filter.1 hj).2
    rw [e]
    refine sum_congr rfl fun m hm => ?_
    rw [eval_C_mul, eval_pow, eval_X, mul_left_comm]
    congr 1
    rw [halfPower, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hr']
    congr 2
    simp only [mem_range] at hm
    have hM' : (M : ℝ) = K + E + 1 := by exact_mod_cast hM
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith
  · have := congrArg (coeff · (M - 1 - l)) hi
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rwa [Finset.sum_eq_single l (fun m hm hne => if_neg (by simp only [mem_range] at hm; omega))
      (fun hl => absurd (mem_range.2 hlM) hl), if_pos rfl] at this

/-- When an exponential polynomial approximating a multiple of the sequence has no coefficient at
a phase, the expansion has none. -/
theorem HasPhaseExpansion.eq_zero_of_polynomial (h : HasPhaseExpansion Z c (2 * E) A)
    (hodd : ∀ i l, Odd l → A i l = 0) {i : ι}
    (hP : ∀ (K : ℕ) (P : ι → ℂ[X]), Tendsto (fun r : ℕ => (r : ℂ) ^ K * Z r -
      ∑ i, (AddCircle.toCircle (c i) : ℂ) ^ r * (P i).eval (r : ℂ)) atTop (𝓝 0) → P i = 0) :
    A i = 0 := by
  funext l
  rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
  · obtain ⟨K, P, ht, hA⟩ := h.exists_polynomial hodd m
    exact hA i (hP K P ht)
  · exact hodd i _ (odd_two_mul_add_one m)

/-- Equal phases may be merged. -/
theorem HasPhaseExpansion.exists_injective (h : HasPhaseExpansion Z c (2 * E) A)
    (hodd : ∀ i l, Odd l → A i l = 0) :
    ∃ (T : ℕ) (c' : Fin T → UnitAddCircle) (B : Fin T → ℕ → ℂ), Function.Injective c' ∧
      HasPhaseExpansion Z c' (2 * E) B ∧ ∀ i l, Odd l → B i l = 0 := by
  classical
  let e := (univ.image c).equivFin
  refine ⟨_, fun j => (e.symm j : UnitAddCircle), _, Subtype.val_injective.comp e.symm.injective,
    h.regroup (fun i => e ⟨c i, mem_image_of_mem c (mem_univ i)⟩) (fun i => by simp),
    fun j l hl => sum_eq_zero fun i _ => hodd i l hl⟩

end Canon

end
