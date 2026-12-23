import Canon.TorusLinkHomology.Variables
import Canon.Lemmas.TorusLinkHomology.FullTwistDegreeZero
import Canon.Lemmas.TorusLinkHomology.EliasHogancamp
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# The series of Elias and Hogancamp at `a = 0` and the closed formula in Hochschild degree zero

The series `f_{0ⁿ}(q, a, t)` of the zero sequence of length `n`, with `a` set to zero, is the
series `∑_σ t ^ (a σ + b σ) * q ^ (c σ)` over all functions `σ : {1, …, n} → ℕ`
(`EliasHogancamp.DegreeZeroFamily.map_series_replicate_false`). Read in the gradings `Q`, `A`,
`T`, the two series therefore have the same coefficients in Hochschild degree zero
(`EliasHogancamp.DegreeZeroFamily.qatCoeff_series_replicate_false`), which turns a computation of
the triply graded homology of the full twist by `f_{0ⁿ}` into the closed formula for its part of
Hochschild degree zero.

The statistics of a function `σ` are `a σ = ∑_m C(|σ⁻¹(m)|, 2)`, the number of pairs `i < j` with
`σ j = σ i + 1` for `b σ`, and `c σ = ∑ i, σ i`. The first two are compared with the list
statistics of `Canon.Lemmas.TorusLinkHomology.FullTwistDegreeZero`, where the recursion at
`a = 0` is solved; the third is the exponent of `q`, so the coefficient of `q ^ d` is a sum over
the finite set `Finset.Nat.antidiagonalTuple n d` of all `σ` with `c σ = d`.
-/

namespace EliasHogancamp

namespace DegreeZeroFamily

open PowerSeries

/-- The sum of the binomial coefficients `C(|σ⁻¹(m)|, 2)` over all `m` may be computed by summing
over any finite set of values that contains the image of the tuple. -/
theorem finsum_choose_card_fiber_eq_sum {n : ℕ} (σ : Fin n → ℕ) (S : Finset ℕ)
    (hS : Finset.univ.image σ ⊆ S) :
    ∑ᶠ m : ℕ, (Finset.univ.filter fun i => σ i = m).card.choose 2 =
      ∑ m ∈ S, (Finset.univ.filter fun i => σ i = m).card.choose 2 := by
  refine finsum_eq_sum_of_support_subset _ fun m hm => hS ?_
  rw [Function.mem_support] at hm
  by_contra h
  apply hm
  have : (Finset.univ.filter fun i => σ i = m) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hi
    exact h (by simp [← hi])
  simp [this]

/-- Prepending a value `s` to a tuple `τ` adds to the statistic `a` the number of entries of `τ`
equal to `s`. -/
theorem finsum_choose_card_fiber_cons {n : ℕ} (s : ℕ) (τ : Fin n → ℕ) :
    ∑ᶠ m : ℕ, (Finset.univ.filter fun i => (Fin.cons s τ : Fin (n + 1) → ℕ) i = m).card.choose 2 =
      (Finset.univ.filter fun i => τ i = s).card +
        ∑ᶠ m : ℕ, (Finset.univ.filter fun i => τ i = m).card.choose 2 := by
  classical
  have hfib : ∀ k, (Finset.univ.filter fun i => (Fin.cons s τ : Fin (n + 1) → ℕ) i = k).card =
      (if s = k then 1 else 0) + (Finset.univ.filter fun i => τ i = k).card := by
    intro k
    simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h1 : Finset.univ.image (Fin.cons s τ : Fin (n + 1) → ℕ) ⊆
      insert s (Finset.univ.image τ) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk
    obtain ⟨i, rfl⟩ := hk
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  have h2 : Finset.univ.image τ ⊆ insert s (Finset.univ.image τ) := Finset.subset_insert _ _
  rw [finsum_choose_card_fiber_eq_sum _ _ h1, finsum_choose_card_fiber_eq_sum _ _ h2]
  simp only [hfib]
  have : ∀ k, ((if s = k then 1 else 0) + (Finset.univ.filter fun i => τ i = k).card).choose 2
      = (if s = k then (Finset.univ.filter fun i => τ i = k).card else 0)
        + ((Finset.univ.filter fun i => τ i = k).card).choose 2 := by
    intro k
    split_ifs with h
    · rw [add_comm 1, Nat.choose_succ_succ, Nat.choose_one_right]
    · simp
  simp only [this, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq]
  simp

/-- Prepending a value `s` to a tuple `τ` adds to the statistic `b` the number of entries of `τ`
equal to `s + 1`. -/
theorem card_pairs_succ_cons {n : ℕ} (s : ℕ) (τ : Fin n → ℕ) :
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2 ∧
        (Fin.cons s τ : Fin (n + 1) → ℕ) p.2 = (Fin.cons s τ : Fin (n + 1) → ℕ) p.1 + 1).card =
      (Finset.univ.filter fun i => τ i = s + 1).card +
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2 = τ p.1 + 1).card := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, false_and, if_false, Fin.succ_pos, true_and, Fin.not_lt_zero,
    Fin.succ_lt_succ_iff, zero_add]

/-- The statistic `a σ = ∑_m C(|σ⁻¹(m)|, 2)` of a tuple is the list statistic `DegreeZero.listA`
of its list of values. -/
theorem finsum_choose_card_fiber_eq_listA {n : ℕ} (σ : Fin n → ℕ) :
    ∑ᶠ m : ℕ, (Finset.univ.filter fun i => σ i = m).card.choose 2 =
      DegreeZero.listA (List.ofFn σ) := by
  induction n with
  | zero => simp [DegreeZero.listA]
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail σ]
    rw [finsum_choose_card_fiber_cons, List.ofFn_succ, DegreeZero.listA, ih,
      DegreeZero.count_ofFn_eq_card]
    rfl

/-- The statistic `b σ` of a tuple, the number of pairs `i < j` with `σ j = σ i + 1`, is the list
statistic `DegreeZero.listB` of its list of values. -/
theorem card_pairs_succ_eq_listB {n : ℕ} (σ : Fin n → ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card =
      DegreeZero.listB (List.ofFn σ) := by
  induction n with
  | zero => simp [DegreeZero.listB]
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail σ]
    rw [card_pairs_succ_cons, List.ofFn_succ, DegreeZero.listB, ih,
      DegreeZero.count_ofFn_eq_card]
    rfl

/-- `f_{0ⁿ}(q, 0, t) = ∑_σ t ^ (a σ + b σ) * q ^ (c σ)`: setting `a = 0` in the series of the zero
sequence of length `n` of Elias and Hogancamp gives the series whose coefficient of `q ^ d` is the
sum of `t ^ (a σ + b σ)` over the `σ : Fin n → ℕ` with `c σ = d`. Here `a ↦ 0`, `t ↦ t` is the
substitution `MvPolynomial.bind₁ ![0, X 1]`, applied to every coefficient. -/
theorem map_series_replicate_false (n : ℕ) :
    PowerSeries.map
        (MvPolynomial.bind₁ ![0, MvPolynomial.X 1] :
          MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ).toRingHom
        (series (List.replicate n false)) =
      PowerSeries.mk fun d => ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
        MvPolynomial.X 1 ^
          ((∑ᶠ m : ℕ, (Finset.univ.filter fun i => σ i = m).card.choose 2) +
            (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card) := by
  refine PowerSeries.ext fun d => ?_
  rw [DegreeZero.coeff_replicate_false_of_recursion (MvPolynomial.X 1)
    (g := fun v => PowerSeries.map _ (series v)) ?_ ?_ ?_, coeff_mk]
  · exact Finset.sum_congr rfl fun σ _ => by
      rw [finsum_choose_card_fiber_eq_listA, card_pairs_succ_eq_listB]
  · simp only [series_nil, map_one]
  · intro v
    simp only [series_append_true, map_mul, PowerSeries.map_C]
    congr 2
    simp
  · intro v
    simp only [series_append_false, map_add, map_mul, PowerSeries.map_X]

/-- Setting `a = 0` in a polynomial in `a` and `t` does not change the coefficients of the pure
powers of `t`. -/
theorem coeff_bind₁_zero (p : MvPolynomial (Fin 2) ℤ) (g : ℕ) :
    MvPolynomial.coeff (Finsupp.single 1 g)
        (MvPolynomial.bind₁ (![0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) p) =
      MvPolynomial.coeff (Finsupp.single 1 g) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hprod : ∏ i ∈ m.support,
        (![0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) i ^ m i =
          0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
      rw [Finset.prod_subset (Finset.subset_univ m.support)
        (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero]), Fin.prod_univ_two]
      rfl
    rw [MvPolynomial.bind₁_monomial, hprod, MvPolynomial.coeff_monomial]
    by_cases h0 : m 0 = 0
    · rw [h0, pow_zero, one_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      by_cases h1 : m 1 = g
      · have hm : m = Finsupp.single 1 g := by
          ext i
          fin_cases i
          · simpa using h0
          · simpa using h1
        rw [if_pos hm, if_pos (by rw [h1]), mul_one]
      · have hm : m ≠ Finsupp.single 1 g := by
          intro h
          apply h1
          rw [h]
          simp
        have hs : Finsupp.single (1 : Fin 2) (m 1) ≠ Finsupp.single 1 g :=
          fun h => h1 (Finsupp.single_injective _ h)
        rw [if_neg hm, if_neg hs, mul_zero]
    · have hm : m ≠ Finsupp.single 1 g := by
        intro h
        apply h0
        rw [h]
        simp
      rw [zero_pow h0, zero_mul, mul_zero, MvPolynomial.coeff_zero, if_neg hm]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

/-- In Hochschild degree zero the coefficient of `Q ^ i * T ^ k` in `f(Q², Q⁻²A, T²Q⁻²)` is the
coefficient of `q ^ ((i + k) / 2) * t ^ (k / 2)` in `f`, for `i` and `k` even with `k ≥ 0` and
`i + k ≥ 0`, and zero otherwise. -/
theorem qatCoeff_zero (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i k : ℤ) :
    qatCoeff f i 0 k =
      if 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + k then
        MvPolynomial.coeff (Finsupp.single 1 (k / 2).toNat) (coeff ((i + k) / 2).toNat f)
      else 0 := by
  unfold qatCoeff qatIndex
  by_cases h : 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + k
  · have h' : (0 : ℤ) ≤ 0 ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * 0 + k :=
      ⟨le_refl 0, h.1, h.2.1, h.2.2.1, by omega⟩
    rw [if_pos h', if_pos h]
    simp
  · have h' : ¬ ((0 : ℤ) ≤ 0 ∧ 0 ≤ k ∧ i % 2 = 0 ∧ k % 2 = 0 ∧ 0 ≤ i + 2 * 0 + k) :=
      fun h'' => h ⟨h''.2.1, h''.2.2.1, h''.2.2.2.1, by omega⟩
    rw [if_neg h', if_neg h]

/-- In Hochschild degree zero the series `f_{0ⁿ}` of the zero sequence of length `n` and the
series `∑_σ t ^ (a σ + b σ) * q ^ (c σ)` have the same coefficients: for all integers `i` and `k`,
the coefficients of `Q ^ i * T ^ k` in `f_{0ⁿ}(Q², Q⁻²A, T²Q⁻²)` and in the second series, read in
the same variables, agree. -/
theorem qatCoeff_series_replicate_false (n : ℕ) (i k : ℤ) :
    qatCoeff (series (List.replicate n false)) i 0 k =
      qatCoeff
        (PowerSeries.mk fun d => ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
          MvPolynomial.X 1 ^
            ((∑ᶠ m : ℕ, (Finset.univ.filter fun i => σ i = m).card.choose 2) +
              (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card))
        i 0 k := by
  rw [qatCoeff_zero, qatCoeff_zero, ← map_series_replicate_false n, PowerSeries.coeff_map]
  refine if_congr Iff.rfl ?_ rfl
  exact (coeff_bind₁_zero _ _).symm

end DegreeZeroFamily

end EliasHogancamp
