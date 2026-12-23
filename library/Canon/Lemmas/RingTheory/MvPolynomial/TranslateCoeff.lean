import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight

/-!
# The two top degrees of a translated polynomial

Translating the variables of a polynomial of degree at most `d` by constants keeps its
coefficients of degree `d` and changes those of degree `d - 1` by a linear form in the translation.

## Main results

* `MvPolynomial.coeff_translate_of_degree_eq`: degree `d`.
* `MvPolynomial.coeff_translate_of_degree_succ_eq`: degree `d - 1`.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Fintype σ] (u : σ → R)

/-- The translation of the variables by constants. -/
noncomputable def translateHom : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i + C (u i)

omit [Fintype σ] in
@[simp]
theorem translateHom_X (i : σ) : translateHom u (X i) = X i + C (u i) :=
  aeval_X _ _

omit [Fintype σ] in
/-- A translated product with a variable. -/
theorem coeff_translateHom_mul_X [DecidableEq σ] (m : MvPolynomial σ R) (j : σ) (α : σ →₀ ℕ) :
    coeff α (translateHom u (m * X j)) =
      (if j ∈ α.support then coeff (α - Finsupp.single j 1) (translateHom u m) else 0) +
        u j * coeff α (translateHom u m) := by
  rw [map_mul, translateHom_X, mul_add, coeff_add, coeff_mul_X', mul_comm _ (C (u j)),
    coeff_C_mul]

omit [Fintype σ] in
/-- A translated monomial agrees with it in its degree and above. -/
theorem coeff_translateHom_monomial :
    ∀ (β : σ →₀ ℕ) (r : R) (α : σ →₀ ℕ), β.degree ≤ α.degree →
      coeff α (translateHom u (monomial β r)) = coeff α (monomial β r) := by
  classical
  intro β
  induction hn : β.degree generalizing β with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    intro r α _
    simp [translateHom]
  | succ n ih =>
    intro r α hα
    obtain ⟨j, hj⟩ : β.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
      simp [h] at hn
    have hβ : β - Finsupp.single j 1 + Finsupp.single j 1 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
        (Finsupp.mem_support_iff.1 hj)))
    set γ := β - Finsupp.single j 1 with hγ
    have hdeg : γ.degree = n := by
      have := congrArg Finsupp.degree hβ
      rw [map_add, Finsupp.degree_single, hn] at this
      omega
    have hm : monomial β r = monomial γ r * X j := by
      rw [← hβ, monomial_add_single, pow_one]
    rw [hm, coeff_translateHom_mul_X, coeff_mul_X', ih γ hdeg r α (by omega)]
    have h0 : coeff α (monomial γ r) = 0 := by
      rw [coeff_monomial, if_neg]
      rintro rfl
      omega
    rw [h0, mul_zero, add_zero]
    split_ifs with h
    · refine ih γ hdeg r _ ?_
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)) : Finsupp.single j 1 ≤ α))
      rw [map_add, Finsupp.degree_single] at this
      omega
    · rfl

/-- The coefficient just below the degree of a translated monomial. -/
theorem coeff_translateHom_monomial_succ :
    ∀ (β : σ →₀ ℕ) (r : R) (α : σ →₀ ℕ), β.degree ≤ α.degree + 1 →
      coeff α (translateHom u (monomial β r)) = coeff α (monomial β r) +
        ∑ i, ((α i + 1 : ℕ) : R) * u i * coeff (α + Finsupp.single i 1) (monomial β r) := by
  classical
  intro β
  induction hn : β.degree generalizing β with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    intro r α _
    rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp [translateHom]
    · rw [coeff_monomial, if_neg, mul_zero]
      intro h
      simpa using congrArg Finsupp.degree h
  | succ n ih =>
    intro r α hα
    obtain ⟨j, hj⟩ : β.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
      simp [h] at hn
    have hβ : β - Finsupp.single j 1 + Finsupp.single j 1 = β :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
        (Finsupp.mem_support_iff.1 hj)))
    set γ := β - Finsupp.single j 1 with hγ
    have hdeg : γ.degree = n := by
      have := congrArg Finsupp.degree hβ
      rw [map_add, Finsupp.degree_single, hn] at this
      omega
    have hm : monomial β r = monomial γ r * X j := by
      rw [← hβ, monomial_add_single, pow_one]
    rw [hm, coeff_translateHom_mul_X, coeff_translateHom_monomial u γ r α (by omega),
      coeff_mul_X']
    have hval : ∀ i, coeff (α + Finsupp.single i 1) (monomial γ r * X j) =
        if j ∈ (α + Finsupp.single i 1).support then
          coeff (α + Finsupp.single i 1 - Finsupp.single j 1) (monomial γ r) else 0 := fun i =>
      coeff_mul_X' _ _ _
    simp only [hval]
    by_cases h : j ∈ α.support
    · have hle : Finsupp.single j 1 ≤ α :=
        Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h))
      obtain ⟨α', rfl⟩ : ∃ α', α = α' + Finsupp.single j 1 :=
        ⟨_, (tsub_add_cancel_of_le hle).symm⟩
      rw [map_add, Finsupp.degree_single] at hα
      rw [if_pos h, if_pos h, add_tsub_cancel_right, ih γ hdeg r α' (by omega)]
      have hmem : ∀ i, j ∈ (α' + Finsupp.single i 1 + Finsupp.single j 1).support := fun i => by
        simp
      simp only [add_right_comm α' (Finsupp.single j 1), add_tsub_cancel_right]
      have hs : ∀ i, ((α' + Finsupp.single j 1 : σ →₀ ℕ) i + 1 : ℕ) =
          (α' i + 1) + if i = j then 1 else 0 := fun i => by
        simp [Finsupp.single_apply, eq_comm]; ring
      simp only [hs, Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hmem]
      ring
    · rw [if_neg h, if_neg h, zero_add, zero_add, Finset.sum_eq_single j]
      · rw [if_pos (by simp), add_tsub_cancel_right, Finsupp.notMem_support_iff.1 h]
        simp
      · intro i _ hi
        rw [if_neg, mul_zero]
        simpa [Finsupp.single_apply, hi] using h
      · simp

omit [Fintype σ] in
/-- A translated polynomial of degree at most `d` keeps its coefficients of degree `d`. -/
theorem coeff_translate_of_degree_eq {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    {α : σ →₀ ℕ} (hα : α.degree = d) : coeff α (translateHom u p) = coeff α p := by
  classical
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  rw [map_sum, coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun β hβ =>
    coeff_translateHom_monomial u β _ α (((le_totalDegree hβ).trans hp).trans_eq hα.symm)

/-- A translated polynomial of degree at most `d` changes in degree `d - 1` by a linear form in
the translation. -/
theorem coeff_translate_of_degree_succ_eq {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    {α : σ →₀ ℕ} (hα : α.degree + 1 = d) :
    coeff α (translateHom u p) =
      coeff α p + ∑ i, ((α i + 1 : ℕ) : R) * u i * coeff (α + Finsupp.single i 1) p := by
  classical
  have key : ∀ β ∈ p.support, coeff α (translateHom u (monomial β (coeff β p))) = _ := fun β hβ =>
    coeff_translateHom_monomial_succ u β (coeff β p) α
      (((le_totalDegree hβ).trans hp).trans_eq hα.symm)
  conv_lhs => rw [as_sum p]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_comm]
  conv_rhs => rw [as_sum p]
  simp only [coeff_sum, Finset.mul_sum]

end MvPolynomial
