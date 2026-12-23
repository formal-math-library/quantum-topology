import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Extension

/-!
# Pieces with classes outside and a sphere in the edge

In an irreducible manifold such a piece is a ball, so its maps to the circle have lifts.

## Main results

* `Canon.Sutured.Piece.HasClassOutside.hasLiftOn_side`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured.Piece

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A map to the circle on a piece with classes outside and a sphere in the edge has a lift. -/
theorem HasClassOutside.hasLiftOn_side {Q : Piece M} (hI : Q.HasClassOutside)
    (hb : Chartwise.SpheresBoundBalls (univ : Set M)) {x : M} (hx : x ∈ Q.edge)
    (hs : Nonempty (connectedComponentIn Q.edge x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {g : M → Circle} (hg : ContinuousOn g Q.side) : HasLiftOn g Q.side := by
  classical
  obtain ⟨e⟩ := Q.isCompactSide.nonempty_homeomorph_closedBall (hI.spheresBoundBalls hb)
    (show Q.height x = 0 from hx) hs
  have hxs : x ∈ Q.side := (show Q.height x = 0 from hx).ge
  have hside : connectedComponentIn {y | 0 ≤ Q.height y} x = Q.side :=
    (connectedComponentIn_subset _ _).antisymm
      (Q.isConnected.isPreconnected.subset_connectedComponentIn hxs subset_rfl)
  let q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Q.side :=
    e.symm.trans (Homeomorph.setCongr hside)
  have hm : ∀ p : I × closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 1 := fun ⟨s, w⟩ => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g (q ⟨0, mem_closedBall_self zero_le_one⟩))
  obtain ⟨L, hL⟩ := exists_lift_of_homotopy
    ⟨fun p => g (q ⟨_, hm p⟩), hg.comp_continuous (by fun_prop) fun p => (q ⟨_, hm p⟩).2⟩
    (ContinuousMap.const _ θ) fun w => by simp [hθ]
  let v : M → ℝ := fun y => if h : y ∈ Q.side then L (q.symm ⟨y, h⟩) else 0
  refine ⟨v, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (L.continuous.comp q.symm.continuous).congr fun y => by
      simp only [domRestrict_apply, v, dif_pos y.2]; rfl
  · simp only [v, dif_pos hy]
    refine (hL _).trans ?_
    simp

end Canon.Sutured.Piece

end
