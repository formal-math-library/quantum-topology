import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.RingTheory.ClusterAlgebra.Geometric

/-!
# Symmetrizing weights and skew-symmetrizable matrices

The proof of the finite type classification names the weights: `Cluster.FiniteType.Symmetrizes d B`
says that `d` makes the exchange matrix `B` skew-symmetric. The official notion
`Matrix.IsSkewSymmetrizable B` only asks for some weights. So a matrix satisfies the official
condition exactly when it has weights in the first sense, and for a matrix that does, the first
condition on `d` compares absolute values of entries.
-/

namespace SharedLemmas

open Cluster.FiniteType

variable {ι : Type*} {B : Matrix ι ι ℤ} {d : ι → ℤ}

/-- A matrix is skew-symmetrizable exactly when some weights symmetrize it. -/
theorem isSkewSymmetrizable_iff_exists_symmetrizes :
    B.IsSkewSymmetrizable ↔ ∃ d, Symmetrizes d B :=
  Iff.rfl

/-- The weights `d` symmetrize `B` exactly when `B` is skew-symmetrizable, `d` is positive and
rescaling the rows of `B` by `d` makes the absolute values of the entries symmetric. -/
theorem symmetrizes_iff_isSkewSymmetrizable_and :
    Symmetrizes d B ↔
      B.IsSkewSymmetrizable ∧ (∀ i, 0 < d i) ∧ ∀ i j, d i * |B i j| = d j * |B j i| := by
  refine ⟨fun h => ⟨⟨d, h⟩, h.1, fun i j => ?_⟩, fun ⟨⟨e, he⟩, hd, h⟩ => ⟨hd, fun i j => ?_⟩⟩
  · rw [← abs_of_pos (h.1 i), ← abs_of_pos (h.1 j), ← abs_mul, ← abs_mul, h.2 i j, abs_neg]
  · have hij := h i j
    rcases lt_trichotomy (B i j) 0 with hB | hB | hB
    · have hB' : 0 < B j i := (Symmetrizes.pos_iff he j i).2 hB
      rw [abs_of_neg hB, abs_of_pos hB'] at hij
      linarith
    · rw [hB, (Symmetrizes.eq_zero_iff he i j).1 hB, mul_zero, mul_zero, neg_zero]
    · have hB' : B j i < 0 := (Symmetrizes.pos_iff he i j).1 hB
      rw [abs_of_pos hB, abs_of_neg hB'] at hij
      linarith

end SharedLemmas
