import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ClassExtension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ClassRank
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ProductChild

/-!
# The rank of the child of a disc

Cut along a disc whose class is not zero, a piece has one child, and its classes extend to the
piece, as on the disc every class is zero. With the class of the disc they have no relation, so
the child has a smaller rank.

## Main results

* `Canon.Sutured.Piece.IsChildOfWidth.classRank_lt_of_disc`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P' : Piece N}
  {φ : N → ℂ} {ε : ℝ}

/-- The child of a disc whose class is not zero has fewer independent classes than the piece. -/
theorem IsChildOfWidth.classRank_lt_of_disc (hc : P.IsChildOfWidth φ ε P') (hφ : P.IsSheet φ)
    (hconn : IsConnected (P.sheet φ)) (hne : ¬ IsNullSheet P φ)
    (hD : Nonempty (P.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) : P'.classRank ∅ < P.classRank ∅ := by
  obtain ⟨g, hg, hind⟩ := P'.exists_classes_card_eq ∅
  obtain ⟨p, m, hp, hm, hpm, hmm, hext, -⟩ := hc.1.exists_sides hφ
  have hside := hc.side_eq_cut hφ hconn.isPreconnected hne
  have hempty : ∀ G : N → Circle, HasLiftOn G ∅ := fun G =>
    ⟨fun _ => 0, continuousOn_const, fun x hx => hx.elim⟩
  have hgc : ∀ i, ContinuousOn (g i) {x | 0 ≤ P.cutHeight φ ε x} := fun i => hside ▸ (hg i).1
  choose G hG hGg _ using fun i => hext (g i) (hgc i) (hasLiftOn_of_homeomorph_closedBall hD
    (((hgc i).comp hp hpm).mul ((hgc i).comp hm hmm).inv))
  refine lt_classRank_of_extensions hφ hne (hempty _) (fun x hx => ?_)
    (fun i => ⟨hG i, hempty _⟩) hGg (hside ▸ hind)
  obtain ⟨hpos : 0 < P.height x, hoff⟩ := P.cutHeight_nonneg_subset hc.1.1 hx
  exact ⟨hpos.le, hoff⟩

end Canon.Sutured.Piece

end
