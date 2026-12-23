import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Avoiding finitely many polynomial conditions by a small perturbation

Finitely many polynomial functions on `σ → ℝ`, none of which vanishes identically, have a common
point of non-vanishing in every box around every point.  This is the form of "general position"
used for polygons: each degenerate configuration is the zero set of a polynomial in the coordinates
of the vertices.
-/

namespace Reidemeister

open MvPolynomial

/-- A nonzero real polynomial in the variables `σ` does not vanish identically on any box
`∏ i, (x₀ i - ε, x₀ i + ε)` with `ε > 0`. -/
theorem exists_eval_ne_zero_of_ne_zero {σ : Type*} {p : MvPolynomial σ ℝ} (hp : p ≠ 0)
    (x₀ : σ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : σ → ℝ, (∀ i, |x i - x₀ i| < ε) ∧ eval x p ≠ 0 := by
  by_contra h
  push Not at h
  apply hp
  refine funext_set (fun i => Set.Ioo (x₀ i - ε) (x₀ i + ε)) (fun i => ?_) (fun x hx => ?_)
  · exact Set.Ioo_infinite (lt_add_of_lt_of_nonneg (sub_lt_self _ hε) hε.le)
  · rw [map_zero]
    refine h x fun i => ?_
    have := hx i (Set.mem_univ i)
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]

/-- Finitely many nonzero real polynomials have a common point of non-vanishing in every box
around every point. -/
theorem exists_forall_eval_ne_zero {σ ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℝ)
    (hp : ∀ k ∈ s, p k ≠ 0) (x₀ : σ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : σ → ℝ, (∀ i, |x i - x₀ i| < ε) ∧ ∀ k ∈ s, eval x (p k) ≠ 0 := by
  have hprod : ∏ k ∈ s, p k ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  obtain ⟨x, hx, hne⟩ := exists_eval_ne_zero_of_ne_zero hprod x₀ hε
  refine ⟨x, hx, fun k hk h0 => hne ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hk h0

/-- Finitely many real functions on `σ → ℝ`, each given by a polynomial and each nonzero at some
point, have a common point of non-vanishing in every box around every point. -/
theorem exists_forall_ne_zero_of_polynomial {σ ι : Type*} (s : Finset ι) (F : ι → (σ → ℝ) → ℝ)
    (hF : ∀ k ∈ s, ∃ p : MvPolynomial σ ℝ, (∀ x, eval x p = F k x) ∧ ∃ y, F k y ≠ 0)
    (x₀ : σ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : σ → ℝ, (∀ i, |x i - x₀ i| < ε) ∧ ∀ k ∈ s, F k x ≠ 0 := by
  classical
  choose! p hp using hF
  have hne : ∀ k ∈ s, p k ≠ 0 := by
    intro k hk h0
    obtain ⟨y, hy⟩ := (hp k hk).2
    apply hy
    rw [← (hp k hk).1 y, h0, map_zero]
  obtain ⟨x, hx, hx'⟩ := exists_forall_eval_ne_zero s p hne x₀ hε
  exact ⟨x, hx, fun k hk => by rw [← (hp k hk).1 x]; exact hx' k hk⟩

end Reidemeister
