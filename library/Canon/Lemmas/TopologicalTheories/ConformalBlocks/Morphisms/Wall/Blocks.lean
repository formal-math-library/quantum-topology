/-
The frame exponent of a block diagonal matrix.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Argument
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Frame exponents of block matrices

A matrix of periods of a disjoint union is block diagonal, and the frame exponent of a block
diagonal matrix is the sum of those of the blocks; an order of the indices does not matter.

## Main results

* `FarTopology.ConformalBlocks.frameExponent_reindex_fromBlocks`.
-/

noncomputable section

namespace FarTopology.ConformalBlocks.FrameCocycle

open Matrix

/-- The frame exponent of a block diagonal matrix, the blocks invertible and the indices in any
order, is the sum of the exponents of the blocks. -/
theorem frameExponent_reindex_fromBlocks {a b n : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ} (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) :
    frameExponent (reindex e e (fromBlocks A 0 0 B)) = frameExponent A + frameExponent B := by
  set M := fromBlocks A 0 0 B
  have hdet : M.det = A.det * B.det := det_fromBlocks_zero₁₂ _ _ _
  have hinv : (reindex e e M)⁻¹ = reindex e e (fromBlocks A⁻¹ 0 0 B⁻¹) := by
    refine inv_eq_left_inv ?_
    rw [reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp [nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
      fromBlocks_one]
  have hmap : (reindex e e M).map (starRingEnd ℂ) =
      reindex e e (fromBlocks (A.map (starRingEnd ℂ)) 0 0 (B.map (starRingEnd ℂ))) := by
    ext i j
    simp only [M, reindex_apply, Matrix.map_apply, submatrix_apply]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j <;> simp
  have hroots : ((reindex e e M)⁻¹ * (reindex e e M).map (starRingEnd ℂ)).charpoly.roots =
      (A⁻¹ * A.map (starRingEnd ℂ)).charpoly.roots +
        (B⁻¹ * B.map (starRingEnd ℂ)).charpoly.roots := by
    rw [hinv, hmap, reindex_apply, reindex_apply, submatrix_mul_equiv, ← reindex_apply,
      charpoly_reindex, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)]
  have harg : frameArgument (reindex e e M) = frameArgument A + frameArgument B := by
    simp only [frameArgument, hroots, Multiset.map_add, Multiset.sum_add]
    ring
  rw [frameExponent, frameExponent, frameExponent, harg, det_reindex_self, hdet, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 hA) (norm_ne_zero_iff.2 hB)]
  push_cast
  ring

end FarTopology.ConformalBlocks.FrameCocycle

end
