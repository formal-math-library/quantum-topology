import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.AnnulusChildRank
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscChildRank

/-!
# The ranks of the children of a product sheet

Cut along a product sheet a piece loses a class, or it keeps the number of its classes and loses
one of those that vanish on the sutures.

## Main results

* `Canon.Sutured.IsProductSheet.classRank_child`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P' : Piece N}
  {φ : N → ℂ} {ε : ℝ}

/-- A child of a piece cut along a product sheet has fewer classes, or as many and fewer of those
that vanish on the sutures. -/
theorem IsProductSheet.classRank_child (hφ : IsProductSheet P φ) (hc : P.IsChildOfWidth φ ε P') :
    P'.classRank ∅ < P.classRank ∅ ∨ P'.classRank ∅ = P.classRank ∅ ∧
      P'.classRank P'.sutures < P.classRank P.sutures := by
  obtain h | ⟨hs, hconn, hne, hD, -⟩ := hφ.2
  · exact (h.classRank_child_le hc).lt_or_eq.imp_right
      fun heq => ⟨heq, h.classRank_sutures_child_lt hc⟩
  · exact .inl (hc.classRank_lt_of_disc hs hconn hne hD)

end Canon.Sutured

end
