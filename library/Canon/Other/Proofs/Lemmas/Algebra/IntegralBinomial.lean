import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Numbers whose rising and falling factorials are divisible

An element `d` of a field of characteristic zero for which both `d (d + 1) ⋯ (d + n) / (n + 1)!`
and `d (d - 1) ⋯ (d - n) / (n + 1)!` are algebraic integers for every `n` is an integer: the
products of the two have conjugates tending to zero, so one of them has norm zero.
-/

open Finset

namespace Canon

universe u

/-- The product of the `(j + 1)² + r` for `j < n` is at most `(n!)²` times a bounded factor. -/
theorem prod_sq_add_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ∏ j ∈ range n, (((j : ℝ) + 1) ^ 2 + r) ≤
      (n.factorial : ℝ) ^ 2 * Real.exp (2 * r * (1 - 1 / ((n : ℝ) + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) ≤ ∏ j ∈ range n, (((j : ℝ) + 1) ^ 2 + r) :=
      Finset.prod_nonneg fun j _ => by positivity
    have h2 : ((n : ℝ) + 1) ^ 2 + r ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (r / ((n : ℝ) + 1) ^ 2) := by
      have := Real.add_one_le_exp (r / ((n : ℝ) + 1) ^ 2)
      calc ((n : ℝ) + 1) ^ 2 + r = ((n : ℝ) + 1) ^ 2 * (r / ((n : ℝ) + 1) ^ 2 + 1) := by
            field_simp; ring
        _ ≤ _ := by gcongr
    have h3 : r / ((n : ℝ) + 1) ^ 2 ≤
        2 * r * (1 / ((n : ℝ) + 1) - 1 / (((n : ℝ) + 1) + 1)) := by
      rw [show 2 * r * (1 / ((n : ℝ) + 1) - 1 / (((n : ℝ) + 1) + 1)) =
        r * 2 / (((n : ℝ) + 1) * (((n : ℝ) + 1) + 1)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hr hn.le]
    rw [Finset.prod_range_succ]
    calc _ ≤ ((n.factorial : ℝ) ^ 2 * Real.exp (2 * r * (1 - 1 / ((n : ℝ) + 1)))) *
          (((n : ℝ) + 1) ^ 2 * Real.exp (r / ((n : ℝ) + 1) ^ 2)) := by gcongr
      _ = ((n + 1).factorial : ℝ) ^ 2 *
          Real.exp (2 * r * (1 - 1 / ((n : ℝ) + 1)) + r / ((n : ℝ) + 1) ^ 2) := by
        rw [Nat.factorial_succ, Real.exp_add]; push_cast; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        push_cast
        linarith

/-- The product of the two quotients is small in absolute value for large `n`. -/
theorem norm_binomial_mul_binomial_le (z : ℂ) (n : ℕ) :
    ‖(∏ j ∈ range (n + 1), (z + (j : ℂ))) / ((n + 1).factorial : ℂ) *
        ((∏ j ∈ range (n + 1), (z - (j : ℂ))) / ((n + 1).factorial : ℂ))‖ ≤
      ‖z‖ ^ 2 * Real.exp (2 * ‖z‖ ^ 2) / ((n : ℝ) + 1) := by
  rw [norm_mul, norm_div, norm_div, div_mul_div_comm, ← norm_mul, ← Finset.prod_mul_distrib,
    norm_prod, Complex.norm_natCast, ← sq, Finset.prod_range_succ']
  have h0 : ‖(z + ((0 : ℕ) : ℂ)) * (z - ((0 : ℕ) : ℂ))‖ = ‖z‖ ^ 2 := by simp [sq]
  rw [h0]
  have hle : ∏ j ∈ range n, ‖(z + ((j + 1 : ℕ) : ℂ)) * (z - ((j + 1 : ℕ) : ℂ))‖ ≤
      (n.factorial : ℝ) ^ 2 * Real.exp (2 * ‖z‖ ^ 2) := by
    calc _ ≤ ∏ j ∈ range n, (((j : ℝ) + 1) ^ 2 + ‖z‖ ^ 2) := by
          refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
          rw [show (z + ((j + 1 : ℕ) : ℂ)) * (z - ((j + 1 : ℕ) : ℂ)) =
            z ^ 2 - ((j + 1 : ℕ) : ℂ) ^ 2 by ring]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_pow, Complex.norm_natCast]
          push_cast
          linarith
      _ ≤ _ := prod_sq_add_le (sq_nonneg _) n
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
        nlinarith [sq_nonneg ‖z‖]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc (∏ j ∈ range n, ‖(z + ((j + 1 : ℕ) : ℂ)) * (z - ((j + 1 : ℕ) : ℂ))‖) * ‖z‖ ^ 2 *
        ((n : ℝ) + 1)
      ≤ (n.factorial : ℝ) ^ 2 * Real.exp (2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 * (((n : ℝ) + 1) ^ 2) := by
        gcongr
        have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        nlinarith
    _ = _ := by rw [hf]; ring

/-- An element of a field of characteristic zero, all of whose rising and falling factorials
divided by factorials are algebraic integers, is an integer. -/
theorem exists_intCast_of_isIntegral_binomial {k : Type u} [Field k] [CharZero k] (d : k)
    (hp : ∀ n : ℕ, IsIntegral ℤ
      ((∏ j ∈ range (n + 1), (d + (j : k))) / ((n + 1).factorial : k)))
    (hm : ∀ n : ℕ, IsIntegral ℤ
      ((∏ j ∈ range (n + 1), (d - (j : k))) / ((n + 1).factorial : k))) :
    ∃ m : ℤ, d = m := by
  classical
  have hd : IsIntegral ℤ d := by simpa using hp 0
  let K := IntermediateField.adjoin ℚ ({d} : Set k)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hd.tower_top
  let x : K := IntermediateField.AdjoinSimple.gen ℚ d
  let Q : ℕ → K := fun n => (∏ j ∈ range (n + 1), (x + (j : K))) / ((n + 1).factorial : K) *
    ((∏ j ∈ range (n + 1), (x - (j : K))) / ((n + 1).factorial : K))
  have hQ : ∀ n, IsIntegral ℤ (Q n) := fun n => by
    refine (isIntegral_algHom_iff ((algebraMap K k).toIntAlgHom)
      (algebraMap K k).injective).1 ?_
    refine (?_ : IsIntegral ℤ (algebraMap K k (Q n)))
    simp only [Q, map_mul, map_div₀, map_prod, map_add, map_sub, map_natCast]
    exact (hp n).mul (hm n)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (Q n)‖ < 1 := by
    obtain ⟨n, hn⟩ := exists_nat_gt
      (∑ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ^ 2 * Real.exp (2 * ‖σ x‖ ^ 2))
    refine ⟨n, fun σ => ?_⟩
    have h1 := norm_binomial_mul_binomial_le (σ x) n
    simp only [Q, map_mul, map_div₀, map_prod, map_add, map_sub, map_natCast]
    refine h1.trans_lt ((div_lt_one (by positivity)).2 ?_)
    have h2 : ‖σ x‖ ^ 2 * Real.exp (2 * ‖σ x‖ ^ 2) ≤
        ∑ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ^ 2 * Real.exp (2 * ‖σ x‖ ^ 2) :=
      Finset.single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ => ‖σ x‖ ^ 2 * Real.exp (2 * ‖σ x‖ ^ 2))
        (fun σ _ => by positivity) (Finset.mem_univ σ)
    linarith
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, Algebra.norm ℚ (Q n) = m := by
    obtain ⟨m, hm'⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ (hQ n))
    exact ⟨m, hm'.symm⟩
  have hQ0 : Q n = 0 := by
    by_contra hne
    have hm0 : m ≠ 0 := fun h0 =>
      hne ((Algebra.norm_eq_zero_iff).1 (by rw [hm', h0, Int.cast_zero]))
    have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ (Q n)
    rw [hm'] at hprod
    have h1 : (1 : ℝ) ≤ ‖∏ σ : K →ₐ[ℚ] ℂ, σ (Q n)‖ := by
      rw [← hprod]
      simpa using (by exact_mod_cast Int.one_le_abs hm0 : (1 : ℝ) ≤ |(m : ℝ)|)
    rw [norm_prod] at h1
    obtain ⟨σ⟩ : Nonempty (K →ₐ[ℚ] ℂ) :=
      ⟨IsAlgClosed.lift⟩
    exact absurd h1 (not_le.2 ((Finset.prod_le_prod (fun τ _ => norm_nonneg _)
      (fun τ _ => show ‖τ (Q n)‖ ≤ Function.update (fun _ => (1 : ℝ)) σ ‖σ (Q n)‖ τ by
        rcases eq_or_ne τ σ with rfl | h
        · simp
        · simpa [h] using (hn τ).le)).trans_lt
      (by rw [Finset.prod_update_of_mem (Finset.mem_univ σ)]; simpa using hn σ)))
  simp only [Q, mul_eq_zero, div_eq_zero_iff, Nat.cast_eq_zero, Nat.factorial_ne_zero,
    or_false, Finset.prod_eq_zero_iff] at hQ0
  rcases hQ0 with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · refine ⟨-(j : ℤ), ?_⟩
    have := congrArg (algebraMap K k) (eq_neg_of_add_eq_zero_left hj)
    simpa [x] using this
  · refine ⟨(j : ℤ), ?_⟩
    have := congrArg (algebraMap K k) (sub_eq_zero.1 hj)
    simpa [x] using this

end Canon
