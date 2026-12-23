/-
The Verlinde numbers are quasi-polynomials in the level.
-/
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.Lemmas.Verlinde.QuasiPolynomial.BoxSums
import Canon.Lemmas.Verlinde.QuasiPolynomial.LatticeSum
import Canon.Lemmas.WittenVolume.VerlindeAsymptotic.Alcove
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Polynomial.Basic

/-!
# Verlinde numbers along a progression of levels

For genus at least `2` the number of level `k` is a quotient of a quasi-polynomial in `k` by a power
of `k + h^∨` and a constant.  As its values are natural numbers, it is a polynomial along each of
the progressions.

## Main statements

* `Verlinde.exists_eval_eq_div`
* `Verlinde.exists_polynomial_number`
-/

open Filter Polynomial Topology QuantumGroup

namespace Verlinde

/-- The values of a polynomial with rational coefficients at the natural numbers have a common
denominator. -/
theorem exists_mul_eval_eq_intCast (p : ℚ[X]) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = N * p.eval (n : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M, hM, hp⟩ := hp
    obtain ⟨N, hN, hq⟩ := hq
    refine ⟨M * N, Nat.mul_pos hM hN, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hp n
    obtain ⟨z, hz⟩ := hq n
    exact ⟨N * y + M * z, by push_cast; rw [hy, hz, eval_add]; ring⟩
  | monomial k a =>
    refine ⟨a.den, a.den_pos, fun n => ⟨a.num * n ^ k, ?_⟩⟩
    rw [eval_monomial, ← mul_assoc, Rat.den_mul_eq_num]
    push_cast
    rfl

/-- A quotient of two polynomials with integral values at the natural numbers is a polynomial. -/
theorem exists_eval_eq_div {P Q : ℚ[X]} (hQ : ∀ n : ℕ, Q.eval (n : ℚ) ≠ 0)
    (h : ∀ n : ℕ, ∃ m : ℤ, (m : ℚ) = P.eval (n : ℚ) / Q.eval (n : ℚ)) :
    ∃ R : ℚ[X], ∀ n : ℕ, R.eval (n : ℚ) = P.eval (n : ℚ) / Q.eval (n : ℚ) := by
  have hQ0 : Q ≠ 0 := fun h0 => hQ 0 (by rw [h0, eval_zero])
  obtain ⟨N, hN, hR⟩ := exists_mul_eval_eq_intCast (P / Q)
  have hdiv : ∀ n : ℕ, P.eval (n : ℚ) / Q.eval (n : ℚ) =
      (P / Q).eval (n : ℚ) + (P % Q).eval (n : ℚ) / Q.eval (n : ℚ) := fun n => by
    conv_lhs => rw [← EuclideanDomain.div_add_mod P Q]
    rw [eval_add, eval_mul, add_div, mul_div_cancel_left₀ _ (hQ n)]
  have ht : Tendsto (fun n : ℕ => (P % Q).eval (n : ℚ) / Q.eval (n : ℚ)) atTop (𝓝 0) :=
    (div_tendsto_atTop_zero_of_degree_lt _ _ (EuclideanDomain.mod_lt P hQ0)).comp
      tendsto_natCast_atTop_atTop
  have hS : P % Q = 0 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (P % Q).eval (n : ℚ) = 0 := by
      have := ht.const_mul (N : ℚ)
      rw [mul_zero] at this
      filter_upwards [this.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      obtain ⟨m, hm⟩ := h n
      obtain ⟨z, hz⟩ := hR n
      have hi : ((N * m - z : ℤ) : ℚ) = N * ((P % Q).eval (n : ℚ) / Q.eval (n : ℚ)) := by
        push_cast
        rw [hm, hz, hdiv]
        ring
      rw [← hi, dist_zero_right, Int.norm_cast_rat, Int.norm_eq_abs] at hn
      have h0 : N * m - z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn)
      rw [h0, Int.cast_zero, zero_eq_mul, div_eq_zero_iff] at hi
      exact (hi.resolve_left (Nat.cast_ne_zero.2 hN.ne')).resolve_right (hQ n)
    obtain ⟨a, ha⟩ := eventually_atTop.1 h1
    exact eq_zero_of_infinite_isRoot _ <| (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((a + n : ℕ) : ℚ)) fun m n hmn => by simpa using hmn).mono <|
        Set.range_subset_iff.2 fun n => ha _ (Nat.le_add_right a n)
  refine ⟨P / Q, fun n => ?_⟩
  rw [hdiv, hS, eval_zero, zero_div, add_zero]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The weights of level `k`, shifted by `ρ`, are the vectors of positive numbers with
`∑ i, a_i^∨ μ i < k + h^∨`. -/
theorem card_levelWeights (hC : C.IsSimple) (k : ℕ) :
    (levelWeights C k).card =
      ((Fintype.piFinset fun _ : I => Finset.range (k + C.dualCoxeterNumber)).filter fun a =>
        (∀ i, 0 < a i) ∧ ∑ i, C.comark i * a i < k + C.dualCoxeterNumber).card := by
  have hc := C.comark_pos (hC.1.exists_isGreatest_roots hC.2.1)
  have hh : C.dualCoxeterNumber = 1 + ∑ i, C.comark i := C.dualCoxeterNumber_eq_sum_comark
  refine Finset.card_nbij' (fun σ i => (σ i + 1).toNat) (fun a i => (a i : ℤ) - 1)
    (fun σ hσ => ?_) (fun a ha => ?_) (fun σ hσ => ?_) fun a ha => ?_
  · obtain ⟨-, -, hd, hk⟩ := WittenVolume.mem_levelWeights_iff_sum.1 hσ
    have hs : ∑ i, C.comark i * (σ i + 1).toNat < k + C.dualCoxeterNumber := by
      have h1 : ((∑ i, C.comark i * (σ i + 1).toNat : ℕ) : ℤ) =
          ∑ i, (C.comark i : ℤ) * σ i + ((∑ i, C.comark i : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul, Int.toNat_of_nonneg (by have := hd i; omega), mul_add, mul_one]
      omega
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_,
      fun i => Int.lt_toNat.2 (Int.lt_add_one_of_le (hd i)), hs⟩
    exact (Nat.le_mul_of_pos_left _ (hc i)).trans_lt
      ((Finset.single_le_sum (f := fun i => C.comark i * (σ i + 1).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt hs)
  · obtain ⟨-, hp, hs⟩ := Finset.mem_filter.1 ha
    refine WittenVolume.mem_levelWeights_iff_sum.2 ⟨hC.1, hC.2.1, fun i => ?_, ?_⟩
    · have := hp i
      simp only
      omega
    · have h1 : ∑ i, (C.comark i : ℤ) * ((a i : ℤ) - 1) =
          ((∑ i, C.comark i * a i : ℕ) : ℤ) - ((∑ i, C.comark i : ℕ) : ℤ) := by
        push_cast
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      omega
  · obtain ⟨-, -, hd, -⟩ := WittenVolume.mem_levelWeights_iff_sum.1 hσ
    funext i
    have := hd i
    simp only
    omega
  · obtain ⟨-, hp, -⟩ := Finset.mem_filter.1 ha
    funext i
    have := hp i
    simp only
    omega

/-- **The Verlinde numbers of one genus are polynomials in the level** along arithmetic
progressions of levels, if they are natural numbers. -/
theorem exists_polynomial_number (hC : C.IsSimple) (g h : ℕ)
    (hN : ∀ k, ∃ m : ℕ, (m : ℂ) = number C k g) :
    ∃ (d : ℕ) (p : ℚ[X]), 0 < d ∧
      ∀ n : ℕ, ((p.eval (n : ℚ) : ℚ) : ℂ) = number C (h + n * d) g := by
  have hh : 0 < C.dualCoxeterNumber := Nat.succ_pos _
  match g with
  | 0 =>
    refine ⟨1, 1, one_pos, fun n => ?_⟩
    have h1 := congrArg ((↑) : ℝ → ℂ) (sum_projectorTrace hC (h + n * 1))
    rw [Complex.ofReal_sum, ← Finset.sum_coe_sort, Complex.ofReal_one] at h1
    rw [eval_one, Rat.cast_one, LevelWeights.number_eq_sum, ← h1]
    exact Finset.sum_congr rfl fun σ _ => (mul_one _).symm.trans (by rw [pow_zero])
  | 1 =>
    obtain ⟨d, hd, hp⟩ := exists_polynomial_card_simplex C.comark
    obtain ⟨p, hp⟩ := hp (h + C.dualCoxeterNumber)
    refine ⟨d, p.comp (Polynomial.C (d : ℚ) * X + Polynomial.C (h + C.dualCoxeterNumber : ℚ)), hd,
      fun n => ?_⟩
    have h1 := hp (h + n * d + C.dualCoxeterNumber) (Nat.add_pos_right _ hh) (by
      rw [show h + n * d + C.dualCoxeterNumber = h + C.dualCoxeterNumber + n * d by ring,
        Nat.add_mul_mod_self_right])
    rw [← card_levelWeights hC] at h1
    rw [LevelWeights.number_eq_sum, eval_comp]
    have h2 : (Polynomial.C (d : ℚ) * X + Polynomial.C (h + C.dualCoxeterNumber : ℚ)).eval (n : ℚ) =
        ((h + n * d + C.dualCoxeterNumber : ℕ) : ℚ) := by
      simp only [eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring
    rw [h2, ← h1, Rat.cast_natCast]
    simp only [pow_one]
    rw [Finset.sum_congr rfl fun σ _ => mul_inv_cancel₀ (Complex.ofReal_ne_zero.2
      (LevelWeights.projectorTrace_pos C _ σ.2).ne'), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_one]
  | s + 2 =>
    obtain ⟨d, hd, hp⟩ := exists_polynomial_sum_box
      fun i (j : hC.1.finite_positiveRoots.toFinset × Bool × Fin (s + 1)) =>
        C.d i * (if j.2.1 then (j.1 : I → ℤ) i else -(j.1 : I → ℤ) i)
    obtain ⟨p, hp⟩ := hp (C.lacingNumber * (h + C.dualCoxeterNumber))
    have hW := hC.1.finite_weylGroup
    have hm := hC.2.1.lacingNumber_pos
    -- `k + h^∨` along the progression
    let T : ℚ[X] := Polynomial.C (d : ℚ) * X + Polynomial.C (h + C.dualCoxeterNumber : ℚ)
    have hT : ∀ n : ℕ, T.eval (n : ℚ) = ((h + n * d + C.dualCoxeterNumber : ℕ) : ℚ) := fun n => by
      simp only [T, eval_add, eval_mul, eval_C, eval_X]
      push_cast
      ring
    let P : ℚ[X] := (Polynomial.C (C.cartan.det : ℚ) *
      ∏ i, Polynomial.C (C.lacingNumber / C.d i : ℚ) * T) ^ (s + 2) *
        p.comp (Polynomial.C (C.lacingNumber : ℚ) * T)
    let Q : ℚ[X] := Polynomial.C (Nat.card C.weylGroup : ℚ) *
      (Polynomial.C (2 * C.lacingNumber : ℚ) * T) ^
        Fintype.card (hC.1.finite_positiveRoots.toFinset × Bool × Fin (s + 1))
    have hnum : ∀ n : ℕ, number C (h + n * d) (s + 2) =
        ((P.eval (n : ℚ) / Q.eval (n : ℚ) : ℚ) : ℂ) := fun n => by
      rw [number_eq_sum_box hC _ s.succ_pos, hp _ (Nat.mul_pos hm (Nat.add_pos_right _ hh)) (by
        rw [show C.lacingNumber * (h + n * d + C.dualCoxeterNumber) =
          C.lacingNumber * (h + C.dualCoxeterNumber) + C.lacingNumber * n * d by ring,
          Nat.add_mul_mod_self_right])]
      have hdiv : ∀ i, ((C.lacingNumber * (h + n * d + C.dualCoxeterNumber) / C.d i : ℕ) : ℚ) =
          C.lacingNumber / C.d i * T.eval (n : ℚ) := fun i => by
        rw [Nat.cast_div ((hC.d_dvd_lacingNumber i).mul_right _)
          (Nat.cast_ne_zero.2 (C.d_pos i).ne'), Nat.cast_mul, ← hT, mul_div_right_comm]
      simp only [P, Q, eval_mul, eval_pow, eval_prod, eval_C, eval_comp, hdiv, Nat.cast_mul, ← hT]
      rw [mul_assoc 2, div_mul_eq_mul_div]
    obtain ⟨R, hR⟩ := exists_eval_eq_div (P := P) (Q := Q) (fun n => by
      simp only [Q, eval_mul, eval_pow, eval_C, hT]
      have := hh
      have := Nat.card_pos (α := C.weylGroup)
      positivity) fun n => by
      obtain ⟨m, hm⟩ := hN (h + n * d)
      exact ⟨m, by exact_mod_cast hm.trans (hnum n)⟩
    exact ⟨d, R, hd, fun n => by rw [hR, hnum]⟩

end Verlinde
