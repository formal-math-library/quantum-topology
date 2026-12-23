/-
Composition of moves.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Moves by smooth isotopies compose

Two moves supported in a set compose to one.

## Main results

* `NormalSurfaces.TorusUniqueness.IsMovedTo.trans`.
-/

open Set
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {U A B C : Set M}

/-- Moves compose. -/
theorem IsMovedTo.trans (h : IsMovedTo U A B) (h' : IsMovedTo U B C) : IsMovedTo U A C := by
  obtain ⟨K, ψ, hK, hKU, hKi, hoff, hψ, h0, h1⟩ := h
  obtain ⟨K', ψ', hK', hK'U, hK'i, hoff', hψ', h0', h1'⟩ := h'
  refine ⟨K ∪ K', fun t => (ψ t).trans (ψ' t), hK.union hK', union_subset hKU hK'U,
    union_subset hKi hK'i, fun t x hx => ?_, ?_, ?_, ?_⟩
  · show ψ' t (ψ t x) = x
    rw [hoff t fun h => hx (.inl h)]
    exact hoff' t fun h => hx (.inr h)
  · exact hψ'.comp (contMDiff_fst.prodMk hψ)
  · ext x
    show ψ' 0 (ψ 0 x) = x
    rw [h0, h0']
    rfl
  · show (fun x => ψ' 1 (ψ 1 x)) '' A = C
    rw [← image_image (ψ' 1) (ψ 1), h1, h1']

end NormalSurfaces.TorusUniqueness
