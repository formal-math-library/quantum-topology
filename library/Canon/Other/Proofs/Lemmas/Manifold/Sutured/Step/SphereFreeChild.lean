import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.CutSphere

/-!
# Children without spheres in their parts

By incompressibility of the parts of the edge of a taut piece no child of a sheet without trivial
rim circle has a sphere in a part of its edge.

## Main results

* `Canon.Sutured.Piece.IsTaut.not_mapsTo_rim_sdiff_sutures`
* `Canon.Sutured.Piece.IsChildOfWidth.sphereFree`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P P' : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- In a taut piece no circle of a rim without trivial circle bounds a disc in the piece off the
sutures. -/
theorem IsTaut.not_mapsTo_rim_sdiff_sutures (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hne : P.sutures.Nonempty) (ht : ¬ P.HasTrivialCircle (P.rim φ)) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hfs : MapsTo f (closedBall 0 1) P.side)
    (hfi : InjOn f (sphere 0 1)) : ¬ MapsTo f (sphere 0 1) (P.rim φ \ P.sutures) := fun hfr => by
  obtain ⟨D, hD, hDE, hDf⟩ := hP.exists_disc_edge hN hne hf hfs hfi
    fun z hz => ⟨(hfr hz).1.1, (hfr hz).2⟩
  refine ht ⟨D, hD.continuousOn, hD.injOn, ?_, hDf ▸ image_subset_iff.2 fun z hz => (hfr hz).1⟩
  have hsign : ∀ z ∈ closedBall (0 : ℂ) 1, P.sign (D z) ≠ 0 := fun z hz h0 =>
    (hDE hz).2 ⟨(hDE hz).1, h0⟩
  have hcon : IsPreconnected (P.sign ∘ D '' closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (P.continuous_sign.comp_continuousOn hD.continuousOn)
  rcases le_total 0 (P.sign (D 0)) with h | h
  · refine .inl fun z hz => ⟨(hDE hz).1, ?_⟩
    by_contra! hneg
    obtain ⟨w, hw, hw0⟩ := hcon.ordConnected.out (mem_image_of_mem _ hz)
      (mem_image_of_mem _ (mem_closedBall_self zero_le_one)) ⟨hneg.le, h⟩
    exact hsign w hw hw0
  · refine .inr fun z hz => ⟨(hDE hz).1, ?_⟩
    by_contra! hpos
    obtain ⟨w, hw, hw0⟩ := hcon.ordConnected.out (mem_image_of_mem _
      (mem_closedBall_self zero_le_one)) (mem_image_of_mem _ hz) ⟨h, hpos.le⟩
    exact hsign w hw hw0

/-- No child of a sheet without trivial rim circle has a sphere in a part of its edge. -/
theorem IsChildOfWidth.sphereFree (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hE : IsConnected P.edge) (hne : P.sutures.Nonempty) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (ht : ¬ P.HasTrivialCircle (P.rim φ)) (hc : P.IsChildOfWidth φ ε P') :
    SphereFree P'.rPlus ∧ SphereFree P'.rMinus := by
  by_contra hs
  obtain ⟨f, hf, hfs, hfi, hfr⟩ := hc.exists_disc_of_not_sphereFree hφ hm hne hE.isPreconnected hs
  exact hP.not_mapsTo_rim_sdiff_sutures hN hne ht hf hfs hfi fun z hz =>
    ⟨(hfr (mem_image_of_mem f hz)).1, (hfr (mem_image_of_mem f hz)).2.2⟩

end Canon.Sutured.Piece

end
