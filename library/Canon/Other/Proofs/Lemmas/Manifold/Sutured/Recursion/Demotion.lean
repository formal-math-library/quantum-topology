import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage

/-!
# Demotions

A demotion forgets some of the sutures to be filled: it stays taut and keeps every frame and the
sutures, with fewer filled sutures, so the measure falls.

## Main results

* `Canon.Sutured.IsDemotion.isTaut`
* `Canon.Sutured.IsDemotion.exists_frame_measureLT`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P P' : Piece N}

/-- A demotion of a taut piece is taut. -/
theorem IsDemotion.isTaut (hP : P.IsTaut) (h : IsDemotion P P') : P'.IsTaut := by
  obtain ⟨hh, hs, -⟩ := h
  cases P; cases P'
  cases hh; cases hs
  exact ⟨hP.spheresBoundBalls, hP.balanced,
    fun g hg => hP.chi_le g ⟨hg.contMDiff, hg.regular, hg.transverse, hg.zero_iff, hg.pos_iff,
      hg.not_sphere⟩⟩

/-- The filled circles of a demotion are some, not all, of those of the piece. -/
theorem IsDemotion.filledCircles_ssubset (h : IsDemotion P P') :
    Frame.filledCircles P' ⊂ Frame.filledCircles P := by
  obtain ⟨hh, hs, hF⟩ := h
  have hsub : P'.filled ⊆ P.filled := hF.1
  have hcomp : ∀ (Q : Piece N), Q.height = P.height → Q.sign = P.sign → ∀ x ∈ Q.filled,
      connectedComponentIn Q.filled x = connectedComponentIn P.sutures x := by
    intro Q hQh hQs x hx
    have he : Q.sutures = P.sutures := by simp only [Piece.sutures, hQh, hQs]
    refine (connectedComponentIn_mono x ?_).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (he ▸ Q.filled_subset hx)) ?_)
    · exact he ▸ Q.filled_subset
    · exact he ▸ Q.filled_components x hx
  refine ⟨?_, fun hback => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, (hcomp P rfl rfl x (hsub hx)).trans (hcomp P' hh hs x hx).symm⟩
  · obtain ⟨x, hx, hx'⟩ := not_subset.1 hF.2
    obtain ⟨y, hy, hye⟩ := hback ⟨x, hx, rfl⟩
    exact hx' (connectedComponentIn_subset _ _ (hye.symm ▸ mem_connectedComponentIn hx))

/-- A demotion keeps the frame and lowers the measure. -/
theorem IsDemotion.exists_frame_measureLT [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (h : IsDemotion P P') (F : Frame O P) :
    ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure := by
  have hfin : (Frame.filledCircles P).Finite := P.finite_sutures_components.subset <| by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, P.filled_subset hx, (connectedComponentIn_mono x P.filled_subset).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (P.filled_subset hx)) (P.filled_components x hx))⟩
  have hlt := ncard_lt_ncard h.filledCircles_ssubset hfin
  obtain ⟨hh, hs, hfill⟩ := h
  cases P; cases P'
  cases hh; cases hs
  exact ⟨{ F with },
    .right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.right _ (.left _ _ hlt)))))))⟩

end Canon.Sutured

end
