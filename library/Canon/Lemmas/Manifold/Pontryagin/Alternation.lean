/-
Alternating sums over the permutations of four indices.
-/
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Alternating sums over the permutations of four indices

`Manifold.altSum f` is the sum of `sign σ * f σ` over the permutations `σ` of `Fin 4`.  A sum of
terms reindexed by a permutation `τ` is the sum times the sign of `τ`.
-/

noncomputable section

namespace Manifold

/-- The sum of `sign σ * f σ` over the permutations `σ` of four indices. -/
def altSum (f : Equiv.Perm (Fin 4) → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * f σ

/-- The alternating sum is additive. -/
theorem altSum_add (f g : Equiv.Perm (Fin 4) → ℝ) :
    altSum (fun σ => f σ + g σ) = altSum f + altSum g := by
  simp [altSum, mul_add, Finset.sum_add_distrib]

/-- The alternating sum respects subtraction. -/
theorem altSum_sub (f g : Equiv.Perm (Fin 4) → ℝ) :
    altSum (fun σ => f σ - g σ) = altSum f - altSum g := by
  simp [altSum, mul_sub, Finset.sum_sub_distrib]

/-- The alternating sum respects multiples. -/
theorem altSum_const_mul (c : ℝ) (f : Equiv.Perm (Fin 4) → ℝ) :
    altSum (fun σ => c * f σ) = c * altSum f := by
  simp only [altSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => mul_left_comm _ _ _

/-- Reindexing by a permutation multiplies the alternating sum by its sign. -/
theorem altSum_comp_mul (f : Equiv.Perm (Fin 4) → ℝ) (τ : Equiv.Perm (Fin 4)) :
    altSum (fun σ => f (σ * τ)) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * altSum f := by
  rw [altSum, altSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  have h : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  calc ((Equiv.Perm.sign σ : ℤ) : ℝ) * f (σ * τ)
      = (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * f (σ * τ)) := by rw [h, one_mul]
    _ = _ := by ring

/-- The alternating sum of a term which an odd permutation of the indices leaves unchanged is
zero. -/
theorem altSum_eq_zero_of_odd {f : Equiv.Perm (Fin 4) → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = -1) (h : ∀ σ, f (σ * τ) = f σ) : altSum f = 0 := by
  have h1 := altSum_comp_mul f τ
  rw [funext h, hτ] at h1
  push_cast at h1
  linarith

/-- The alternating sum of a term reindexed by an even permutation is the alternating sum. -/
theorem altSum_eq_of_even {f g : Equiv.Perm (Fin 4) → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = 1) (h : ∀ σ, g σ = f (σ * τ)) : altSum g = altSum f := by
  have h1 := altSum_comp_mul f τ
  rw [hτ] at h1
  rw [funext h, h1]
  simp

/-- The alternating sum of a term reindexed by an odd permutation is minus the alternating sum. -/
theorem altSum_eq_neg_of_odd {f g : Equiv.Perm (Fin 4) → ℝ} {τ : Equiv.Perm (Fin 4)}
    (hτ : Equiv.Perm.sign τ = -1) (h : ∀ σ, g σ = f (σ * τ)) : altSum g = -altSum f := by
  have h1 := altSum_comp_mul f τ
  rw [hτ] at h1
  rw [funext h, h1]
  simp

end Manifold

end
