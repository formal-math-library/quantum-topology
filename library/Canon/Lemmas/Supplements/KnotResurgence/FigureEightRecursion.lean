/-
Operators that kill the descendant series of the figure-eight knot.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEight
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The q-difference equation of the figure-eight knot

The solutions of the q-difference equation of Garoufalidis, Gu and Mariño have two values that
determine all others, with Laurent polynomials in `q` as coefficients.  Therefore a linear operator
that kills the series `G⁰` and `G¹` kills all solutions, over every field.

## Main results

* `Supplements.FigureEight.exists_recursion`, `Supplements.FigureEight.eq_of_recursion`
* `Supplements.FigureEight.sum_eq_zero_of_descendants`
-/

noncomputable section

open LaurentPolynomial

open FigureEightDescendant (casoratian gOne gZero recurrence recurrence_gOne)

open FurtherTheorems.StateIntegral.FigureEight (int_induction)

namespace Supplements.FigureEight

/-- A linear recursion of order two whose outer coefficients are `1` has solutions with any two
values at `0` and `1`. -/
theorem exists_recursion {R : Type*} [CommRing R] (c : ℤ → R) (x y : R) :
    ∃ f : ℤ → R, f 0 = x ∧ f 1 = y ∧ ∀ k, f (k + 1) - c k * f k + f (k - 1) = 0 := by
  let next : Equiv.Perm (ℤ × R × R) :=
    { toFun := fun z => (z.1 + 1, z.2.2, c (z.1 + 1) * z.2.2 - z.2.1)
      invFun := fun z => (z.1 - 1, c z.1 * z.2.1 - z.2.2, z.2.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  let z (k : ℤ) : ℤ × R × R := (next ^ k) (0, x, y)
  have step (k : ℤ) : z (k + 1) = next (z k) := by
    simp only [z, add_comm k, zpow_one_add, Equiv.Perm.mul_apply]
  have h (k : ℤ) : (z k).1 = k := by
    refine int_induction (P := fun k => (z k).1 = k) rfl (fun k ih => ?_) (fun k ih => ?_) k
    · rw [step]
      exact congrArg (· + 1) ih
    · rw [step] at ih
      exact add_right_cancel ih
  have h' (k : ℤ) : (z (k + 1)).2.1 = (z k).2.2 := by
    rw [step]
    rfl
  refine ⟨fun k => (z k).2.1, rfl, h' 0, fun k => ?_⟩
  have e := congrArg (·.2.2) (step (k - 1))
  simp only [sub_add_cancel, next, Equiv.coe_fn_mk, h, ← h'] at e
  linear_combination e

/-- A solution of such a recursion is determined by two consecutive values. -/
theorem eq_of_recursion {R : Type*} [CommRing R] {c f g : ℤ → R}
    (hf : ∀ k, f (k + 1) - c k * f k + f (k - 1) = 0)
    (hg : ∀ k, g (k + 1) - c k * g k + g (k - 1) = 0) (h₀ : f 0 = g 0) (h₁ : f 1 = g 1) (k : ℤ) :
    f k = g k := by
  refine (int_induction (P := fun k => f k = g k ∧ f (k + 1) = g (k + 1)) ⟨h₀, h₁⟩
    (fun k ih => ⟨ih.2, ?_⟩) (fun k ih => ⟨?_, ih.1⟩) k).1
  all_goals
    have h2 := hf (k + 1)
    have h3 := hg (k + 1)
    rw [add_sub_cancel_right] at h2 h3
  · linear_combination h2 - h3 + c (k + 1) * ih.2 - ih.1
  · linear_combination h2 - h3 + c (k + 1) * ih.1 - ih.2

/-- The value of a Laurent polynomial with integer coefficients. -/
abbrev evalInt {K : Type*} [Field K] {q : K} (hq : q ≠ 0) : ℤ[T;T⁻¹] →+* K :=
  eval₂ (Int.castRingHom K) (Units.mk0 q hq)

/-- A Laurent polynomial that vanishes in the punctured disc is zero. -/
theorem eq_zero_of_evalInt {p : ℤ[T;T⁻¹]}
    (h : ∀ (q : ℂ) (hq : q ≠ 0), ‖q‖ < 1 → evalInt hq p = 0) : p = 0 := by
  obtain ⟨n, f, hf⟩ := p.exists_T_pow
  have h1 : f = 0 := by
    refine (Polynomial.map_eq_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).1
      ((f.map (Int.castRingHom ℂ)).eq_zero_of_infinite_isRoot
        (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 2 : ℕ) : ℂ)⁻¹)
          (fun a b h => by simpa using h) fun n => ?_))
    have h0 : ((n + 2 : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (n + 1).succ_ne_zero)
    have h2 := congrArg (evalInt h0) hf
    rw [map_mul, h _ h0, zero_mul, eval₂_toLaurent] at h2
    · exact (Polynomial.eval_map ..).trans h2
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_succ_succ n)
  rw [h1, map_zero, zero_eq_mul] at hf
  exact hf.resolve_right (isUnit_T _).ne_zero

variable {n : ℕ} {c k j s : Fin n → ℤ} {l : ℤ}

/-- The value of an operator at a solution, in terms of two values of the solution. -/
theorem sum_eq_evalInt {P Q : ℤ → ℤ[T;T⁻¹]} (hP₀ : P 0 = 1) (hP₁ : P 1 = 0)
    (hP : ∀ m, P (m + 1) - (2 - T (l + m)) * P m + P (m - 1) = 0) (hQ₀ : Q 0 = 0) (hQ₁ : Q 1 = 1)
    (hQ : ∀ m, Q (m + 1) - (2 - T (l + m)) * Q m + Q (m - 1) = 0) {K : Type*} [Field K] {q : K}
    (hq : q ≠ 0) {y : ℤ → K} (hy : ∀ m, y (m + 1) - (2 - q ^ m) * y m + y (m - 1) = 0) :
    ∑ i, c i * q ^ (k i + j i * l) * y (l + s i) =
      evalInt hq (∑ i, C (c i) * T (k i + j i * l) * P (s i)) * y l +
        evalInt hq (∑ i, C (c i) * T (k i + j i * l) * Q (s i)) * y (l + 1) := by
  have hT (m : ℤ) : evalInt hq (T m) = q ^ m := by
    rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  have h (m : ℤ) : y (l + m) = evalInt hq (P m) * y l + evalInt hq (Q m) * y (l + 1) := by
    refine eq_of_recursion (c := fun m => 2 - q ^ (l + m)) (f := fun m => y (l + m))
      (g := fun m => evalInt hq (P m) * y l + evalInt hq (Q m) * y (l + 1)) (fun m => ?_)
      (fun m => ?_) (by simp [hP₀, hQ₀]) (by simp [hP₁, hQ₁]) m
    · rw [← add_assoc, ← add_sub_assoc, hy]
    · have h1 := congrArg (evalInt hq) (hP m)
      have h2 := congrArg (evalInt hq) (hQ m)
      simp only [map_add, map_sub, map_mul, map_ofNat, map_zero, hT] at h1 h2
      linear_combination y l * h1 + y (l + 1) * h2
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h (s i), map_mul, hT, eval₂_C, Int.coe_castRingHom]
  ring

/-- **An operator that kills `G⁰` and `G¹` kills all solutions**. -/
theorem sum_eq_zero_of_descendants (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      ∑ i, c i * q ^ (k i + j i * l) * gZero q (l + s i) = 0 ∧
        ∑ i, c i * q ^ (k i + j i * l) * gOne q (l + s i) = 0) {K : Type*} [Field K] {q : K}
    (hq : q ≠ 0) {y : ℤ → K} (hy : ∀ m, y (m + 1) - (2 - q ^ m) * y m + y (m - 1) = 0) :
    ∑ i, c i * q ^ (k i + j i * l) * y (l + s i) = 0 := by
  obtain ⟨P, hP₀, hP₁, hP⟩ := exists_recursion (fun m => 2 - T (l + m) : ℤ → ℤ[T;T⁻¹]) 1 0
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := exists_recursion (fun m => 2 - T (l + m) : ℤ → ℤ[T;T⁻¹]) 0 1
  have key (z : ℂ) (hz : z ≠ 0) (hz' : ‖z‖ < 1) :
      evalInt hz (∑ i, C (c i) * T (k i + j i * l) * P (s i)) = 0 ∧
        evalInt hz (∑ i, C (c i) * T (k i + j i * l) * Q (s i)) = 0 := by
    obtain ⟨h₀, h₁⟩ := h z hz hz'
    have hc := casoratian hz hz' l
    rw [sum_eq_evalInt hP₀ hP₁ hP hQ₀ hQ₁ hQ hz (recurrence hz hz')] at h₀
    rw [sum_eq_evalInt hP₀ hP₁ hP hQ₀ hQ₁ hQ hz (recurrence_gOne hz hz')] at h₁
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_left two_ne_zero
    · linear_combination gOne z (l + 1) * h₀ - gZero z (l + 1) * h₁ -
        evalInt hz (∑ i, C (c i) * T (k i + j i * l) * P (s i)) * hc
    · linear_combination gZero z l * h₁ - gOne z l * h₀ -
        evalInt hz (∑ i, C (c i) * T (k i + j i * l) * Q (s i)) * hc
  rw [sum_eq_evalInt hP₀ hP₁ hP hQ₀ hQ₁ hQ hq hy, eq_zero_of_evalInt fun z hz h => (key z hz h).1,
    eq_zero_of_evalInt fun z hz h => (key z hz h).2]
  simp

end Supplements.FigureEight

end
