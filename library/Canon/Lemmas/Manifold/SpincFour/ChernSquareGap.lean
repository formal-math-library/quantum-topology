/-
The squares of the first Chern classes of the spin-c structures of a closed four-manifold.
-/
import Canon.Lemmas.Manifold.SpincFour.IndexFormula
import Canon.Lemmas.Manifold.SpincFour.TwistedIndex

/-!
# Squares of first Chern classes modulo eight

On a closed oriented Riemannian four-manifold the index formula makes `c₁²` of a spin-c structure
the signature plus eight times an integer.  So the squares of two structures differ by a multiple of
eight.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.exists_eight_mul`.
-/

open scoped Manifold ContDiff

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) X}

/-- The squares of the first Chern classes of two spin-c structures differ by a multiple of eight. -/
theorem exists_eight_mul {S S' : SpincStructureFour g o} (A : DeterminantConnection S)
    (A' : DeterminantConnection S') {q q' : ℝ} (hq : A.lineConnection.IsChernSquare o q)
    (hq' : A'.lineConnection.IsChernSquare o q') : ∃ k : ℤ, q' - q = 8 * k := by
  have h := A.eight_mul_index_add hq
  have h' := A'.eight_mul_index_add hq'
  rw [index_twisted_eq_signature] at h h'
  exact ⟨_ - _, by rw [← h, ← h', add_sub_add_right_eq_sub, ← mul_sub, ← Int.cast_sub]⟩

end Manifold.SpincStructureFour.DeterminantConnection
