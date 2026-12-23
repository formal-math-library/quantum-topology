import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric points

The Lagrangians of matchings are compared over increasing real points symmetric to zero.  The
standard ones are the integers `-n, …, -1, 1, …, n`.

## Main definitions

* `SymplecticKhovanov.symmetricPoints`
-/

/-- The points `-n, …, -1, 1, …, n`. -/
def SymplecticKhovanov.symmetricPoints (n : ℕ) (k : Fin (2 * n)) : ℝ :=
  if k.val < n then (k.val : ℝ) - n else (k.val : ℝ) - n + 1

open SymplecticKhovanov

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The sum of symmetric real points is zero. -/
theorem sum_eq_zero_of_symmetric {m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ k, μ k.rev = -μ k) :
    ∑ k, μ k = 0 := by
  have h : ∑ k, μ (Fin.rev k) = ∑ k, μ k := Equiv.sum_comp Fin.revPerm μ
  simp only [hμ, Finset.sum_neg_distrib] at h
  linarith

/-- Increasing symmetric points, even in number, are not zero. -/
theorem ne_zero_of_symmetric {μ : Fin (2 * n) → ℝ} (hμ : StrictMono μ) (hμ' : ∀ k, μ k.rev = -μ k)
    (k : Fin (2 * n)) : μ k ≠ 0 := fun h => by
  have h1 : k.rev = k := hμ.injective (by rw [hμ', h, neg_zero])
  have h2 := congrArg Fin.val h1
  rw [Fin.val_rev] at h2
  omega

/-- The symmetric points increase. -/
theorem strictMono_symmetricPoints (n : ℕ) : StrictMono (symmetricPoints n) := fun i j hij => by
  have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Fin.lt_def.1 hij
  unfold symmetricPoints
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact absurd (Fin.lt_def.1 hij) (by omega)
  · linarith

theorem symmetricPoints_rev (k : Fin (2 * n)) :
    symmetricPoints n k.rev = -symmetricPoints n k := by
  have h1 : (k.rev.val : ℝ) = 2 * n - 1 - k.val := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 := Fin.val_rev k
  unfold symmetricPoints
  split_ifs <;> first | omega | linarith

/-- The symmetric points have sum zero. -/
theorem sum_symmetricPoints (n : ℕ) : ∑ k, symmetricPoints n k = 0 :=
  sum_eq_zero_of_symmetric symmetricPoints_rev

end FurtherTheory.SymplecticKhovanov
