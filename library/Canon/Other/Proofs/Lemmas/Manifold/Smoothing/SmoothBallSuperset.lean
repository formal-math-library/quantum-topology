import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening

/-!
# Coordinate balls inside smooth coordinate balls

In a smooth three-manifold every closed topological coordinate ball lies in a closed smooth one.

## Main results

* `Canon.Smoothing.exists_isLocalDiffeomorph_closedBall_superset`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- The image of the closed unit ball under an open embedding of space is contained in that of a
closed ball under a smooth open embedding of space. -/
theorem exists_isLocalDiffeomorph_closedBall_superset {f : E3 → N} (hf : IsOpenEmbedding f) :
    ∃ (g : E3 → N) (R : ℝ), IsOpenEmbedding g ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g ∧ 0 < R ∧
      f '' closedBall 0 1 ⊆ g '' closedBall 0 R ∧ range g ⊆ range f := by
  let e : OpenPartialHomeomorph E3 N := hf.toOpenPartialHomeomorph f
  obtain ⟨τ, -, hdist, hreg⟩ := exists_regular_near handleStraightens e
    (C := closedBall (0 : E3) 3) (isCompact_closedBall _ _) (by simp [e]) (η := 1) one_pos
  let u := OpenPartialHomeomorph.univBall (0 : E3) 3
  have hut : u.target = ball (0 : E3) 3 := OpenPartialHomeomorph.univBall_target _ three_pos
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hu : IsOpenEmbedding u := u.isOpenEmbedding hus
  have hu3 : ∀ y, u y ∈ ball (0 : E3) 3 := fun y => hut ▸ u.map_source (by simp [hus])
  have hul : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u := fun y =>
    ⟨{ toPartialEquiv := u.toPartialEquiv
       open_source := u.open_source
       open_target := u.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := by
         rw [hut]
         exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn },
      by simp [hus], fun _ _ => rfl⟩
  have hK : IsCompact (u ⁻¹' closedBall (0 : E3) 2) := by
    refine hu.isInducing.isCompact_preimage' (isCompact_closedBall _ _) fun z hz => ?_
    have hz3 : z ∈ u.target :=
      hut.symm ▸ mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))
    exact ⟨u.symm z, u.right_inv hz3⟩
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  refine ⟨e ∘ τ ∘ u, R, (hf.comp τ.isOpenEmbedding).comp hu, fun y => ?_, hR, ?_,
    range_comp_subset_range _ f⟩
  · exact (hul y).comp (K := 𝓡 3) (P := N) (hreg (ball_subset_closedBall (hu3 y)))
  · rintro _ ⟨y, hy, rfl⟩
    have h2 : τ.symm y ∈ closedBall (0 : E3) 2 := by
      have h := hdist (τ.symm y)
      rw [τ.apply_symm_apply, dist_comm] at h
      have := dist_triangle (τ.symm y) y 0
      rw [mem_closedBall] at hy ⊢
      linarith
    have h3 : τ.symm y ∈ u.target :=
      hut.symm ▸ mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h2).trans_lt (by norm_num))
    refine ⟨u.symm (τ.symm y), hKR ?_, ?_⟩
    · show u (u.symm (τ.symm y)) ∈ closedBall (0 : E3) 2
      rwa [u.right_inv h3]
    · show e (τ (u (u.symm (τ.symm y)))) = f y
      rw [u.right_inv h3, τ.apply_symm_apply]
      rfl

end Canon.Smoothing

end
