/-
Sequences with the recursion of an exponential series.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Exponential sequences

The coefficients `e_m` of `exp (∑ s_i t^(i+1) / (i+1))` satisfy `(m + 1) e_(m+1) = ∑ s_i e_l`,
summed over `i + l = m`, and are determined by it, in any algebra over `ℂ`.

## Main definitions

* `StableMappingClass.Recon.IsExpSeq s e`: the recursion.

## Main results

* `IsExpSeq.unique`, `IsExpSeq.map`: uniqueness, functoriality.
* `IsExpSeq.mul`: the exponential of a sum is the product.
* `isExpSeq_one_neg`: `exp (-∑ w^j t^j / j) = 1 - w t`.
-/

open Finset

noncomputable section

namespace StableMappingClass.Recon

variable {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S] {s t e f : ℕ → R}

/-- The recursion of the coefficients of an exponential. -/
structure IsExpSeq (s e : ℕ → R) : Prop where
  /-- The first term is one. -/
  zero : e 0 = 1
  /-- The recursion. -/
  succ : ∀ m : ℕ, ((m + 1 : ℕ) : ℂ) • e (m + 1) = ∑ p ∈ antidiagonal m, s p.1 * e p.2

namespace IsExpSeq

/-- The coefficients are determined. -/
theorem unique (he : IsExpSeq s e) (hf : IsExpSeq s f) : e = f := by
  refine funext fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases m with _ | m
  · rw [he.zero, hf.zero]
  · refine smul_right_injective R (r := ((m + 1 : ℕ) : ℂ)) (by exact_mod_cast Nat.succ_ne_zero m) ?_
    simp only [he.succ, hf.succ]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.2 (by omega)]

/-- A homomorphism preserves the recursion. -/
theorem map (φ : R →ₐ[ℂ] S) (he : IsExpSeq s e) :
    IsExpSeq (fun i => φ (s i)) fun i => φ (e i) where
  zero := by rw [he.zero, map_one]
  succ m := by
    rw [← map_smul, he.succ, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_mul φ _ _

/-- **The exponential of a sum.** -/
theorem mul (he : IsExpSeq s e) (hf : IsExpSeq t f) (ht : ∀ i x, Commute (t i) x) :
    IsExpSeq (fun i => s i + t i) fun m => ∑ p ∈ antidiagonal m, e p.1 * f p.2 where
  zero := by simp [he.zero, hf.zero]
  succ m := by
    have h1 : ∑ p ∈ antidiagonal (m + 1), ((p.1 : ℕ) : ℂ) • (e p.1 * f p.2) =
        ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.1, s q.1 * e q.2 * f p.2 := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      rw [Nat.cast_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← smul_mul_assoc, he.succ, Finset.sum_mul]
    have h2 : ∑ p ∈ antidiagonal (m + 1), ((p.2 : ℕ) : ℂ) • (e p.1 * f p.2) =
        ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, t q.1 * (e p.1 * f q.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ']
      rw [Nat.cast_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_smul_comm, hf.succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, ← (ht q.1 _).eq, mul_assoc]
    calc ((m + 1 : ℕ) : ℂ) • ∑ p ∈ antidiagonal (m + 1), e p.1 * f p.2
        = ∑ p ∈ antidiagonal (m + 1), ((p.1 : ℕ) : ℂ) • (e p.1 * f p.2) +
            ∑ p ∈ antidiagonal (m + 1), ((p.2 : ℕ) : ℂ) • (e p.1 * f p.2) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [← add_smul, ← hp, Nat.cast_add]
      _ = ∑ p ∈ antidiagonal m,
            (s p.1 + t p.1) * ∑ q ∈ antidiagonal p.2, e q.1 * f q.2 := by
          rw [h1, h2, Finset.sum_sigma', Finset.sum_sigma']
          simp only [add_mul, Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_bij' (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
              (fun x _ => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
            all_goals
              rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
              simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
            · obtain ⟨h1, h2⟩ := hx
              exact ⟨by omega, trivial⟩
            · obtain ⟨h1, h2⟩ := hx
              exact ⟨by omega, trivial⟩
            · obtain ⟨-, rfl⟩ := hx; rfl
            · obtain ⟨-, rfl⟩ := hx; rfl
            · exact mul_assoc _ _ _
          · refine Finset.sum_bij' (fun x _ => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
              (fun x _ => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
            all_goals
              rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
              simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
            · obtain ⟨h1, h2⟩ := hx
              exact ⟨by omega, trivial⟩
            · obtain ⟨h1, h2⟩ := hx
              exact ⟨by omega, trivial⟩
            · obtain ⟨-, rfl⟩ := hx; rfl
            · obtain ⟨-, rfl⟩ := hx; rfl

omit [Algebra ℂ R] in
/-- The truncated product with `1 - w t`. -/
theorem sum_range_mul_one_neg (e : ℕ → R) (w : R) (N : ℕ) :
    ∑ m ∈ range (N + 1), ∑ p ∈ antidiagonal m,
        e p.1 * (if p.2 = 0 then 1 else if p.2 = 1 then -w else 0) =
      (∑ m ∈ range N, e m) * (1 - w) + e N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.Nat.sum_antidiagonal_succ', Finset.sum_range_succ e N,
      add_mul, if_pos rfl, mul_one, Finset.sum_eq_single (N, 0)]
    · simp only [zero_add, Nat.succ_ne_zero, if_false, if_true]
      noncomm_ring
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hb : b ≠ 0 := fun h => hne (by simp only [Prod.mk.injEq]; omega)
      simp [hb]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero N)) h

end IsExpSeq

/-- **The exponential of the logarithm of `1 - w t`.** -/
theorem isExpSeq_one_neg (w : R) : IsExpSeq (fun i => -w ^ (i + 1))
    fun m => if m = 0 then 1 else if m = 1 then -w else 0 where
  zero := if_pos rfl
  succ m := by
    rcases m with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, if_false, Nat.succ.injEq, smul_zero]
      symm
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.sum_eq_single (m, 0)]
      · simp [pow_succ]
      · rintro ⟨a, b⟩ hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hb : b ≠ 0 := fun h => hne (by simp only [Prod.mk.injEq]; omega)
        simp [hb]
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero m)) h

end StableMappingClass.Recon
