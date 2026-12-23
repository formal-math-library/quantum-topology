import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness of the integral of a family of curves

The terms of the preliminary Kontsevich integral are given by their values under all linear
functionals, so a family of curves has at most one integral.

## Main results

* `Canon.Kontsevich.HasIntegral.unique`
-/

noncomputable section

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Curves have at most one integral. -/
theorem HasIntegral.unique {Z Z' : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (h : HasIntegral γ Z) (h' : HasIntegral γ Z') : Z = Z' := by
  funext m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, (h m φ).2, (h' m φ).2, sub_self]

end Canon.Kontsevich

end
