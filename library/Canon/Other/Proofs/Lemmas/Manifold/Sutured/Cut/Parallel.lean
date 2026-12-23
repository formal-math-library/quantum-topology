import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# Rim circles parallel to filled sutures

Parallelism to a filled suture is a property of whole circles of the rim, and such a circle meets
no suture.

## Main results

* `Canon.Sutured.Piece.IsParallelToFilled.of_mem_component`
* `Canon.Sutured.Piece.IsParallelToFilled.sign_ne_zero`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {x y : N}

/-- The parallel circles are whole components of the rim. -/
theorem IsParallelToFilled.of_mem_component (h : P.IsParallelToFilled φ x)
    (hy : y ∈ connectedComponentIn (P.rim φ) x) : P.IsParallelToFilled φ y := by
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  rw [← connectedComponentIn_eq hy]
  exact h.2

/-- A point of a rim circle parallel to a filled suture is on no suture. -/
theorem IsParallelToFilled.sign_ne_zero (h : P.IsParallelToFilled φ x) : P.sign x ≠ 0 := by
  obtain ⟨hx, c, -, -, -, h0, -, hs⟩ := h
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩ := h0.ge (mem_connectedComponentIn hx)
  exact hzt ▸ hs z t (by simp [show t = 0 from ht])

end Canon.Sutured.Piece

end
