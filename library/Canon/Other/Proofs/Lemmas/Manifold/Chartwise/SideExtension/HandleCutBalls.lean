import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spheres in a cut side bound balls in it

A ball in a side bounded by a sphere in the cut side lies in the cut side: from each point of the
side that the cut removes a segment of the chart leads, outside the cut side, to the edge.

## Main results

* `Canon.Chartwise.IsHandleCut.spheresBoundBalls`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] in
/-- A point that the cut removes from the side is joined to its edge outside the cut side. -/
private theorem exists_preconnected_to_edge (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    {x : N} (hx : 0 < h x) (hx₁ : h₁ x ≤ 0) :
    ∃ C : Set N, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, h₁ y ≤ 0) ∧ ∃ y ∈ C, h y = 0 := by
  obtain ⟨p, hp, rfl⟩ : x ∈ e '' slab τ :=
    by_contra fun hm => hx₁.not_gt ((hc.pos_iff x hm).2 hx)
  have hp1 : ‖p.1‖ < 1 := (he.pos_iff p (hc.slab_subset hp)).1 hx
  have hm : handleModel τ p ≤ 0 :=
    not_lt.1 fun hm => hx₁.not_gt ((hc.pos_iff_chart p (hc.slab_subset hp)).2 hm)
  obtain ⟨u, hu, hpu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖p.1‖ • u = p.1 := by
    rcases eq_or_ne p.1 0 with h0 | h0
    · exact ⟨1, by simp, by simp [h0]⟩
    · exact ⟨‖p.1‖⁻¹ • p.1, by simp [h0], smul_inv_smul₀ (norm_ne_zero_iff.2 h0) _⟩
  set γ : ℝ → ℂ × ℝ := fun s => (s • u, p.2)
  have hnorm : ∀ s ∈ Icc ‖p.1‖ 1, ‖(γ s).1‖ = s := fun s hs => by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg ((norm_nonneg _).trans hs.1)]
  have hγ : MapsTo γ (Icc ‖p.1‖ 1) (slab τ) := fun s hs =>
    ⟨mem_closedBall_zero_iff.2 ((hnorm s hs).trans_le (by linarith [hs.2, hc.pos])), hp.2⟩
  refine ⟨e '' (γ '' Icc ‖p.1‖ 1), ?_, ⟨p, ⟨‖p.1‖, left_mem_Icc.2 hp1.le, ?_⟩, rfl⟩, ?_,
    e (γ 1), mem_image_of_mem e (mem_image_of_mem γ (right_mem_Icc.2 hp1.le)), ?_⟩
  · exact ((isPreconnected_Icc.image γ (by fun_prop)).image e (e.continuousOn.mono
      (hγ.image_subset.trans hc.slab_subset)))
  · exact Prod.ext hpu rfl
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine not_lt.1 fun hpos => ?_
    have h2 := (hc.pos_iff_chart _ (hc.slab_subset (hγ hs))).1 hpos
    have h3 : handleModel τ (γ s) ≤ handleModel τ p := by
      rw [handleModel, handleModel, hnorm s hs]
      exact sub_le_sub_right (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hs.1 2) 1) _
    linarith
  · exact (he.eq_zero_iff _ (hc.slab_subset (hγ (right_mem_Icc.2 hp1.le)))).2
      (hnorm 1 (right_mem_Icc.2 hp1.le))

/-- If spheres in the open side bound balls in it, so do those in the open cut side. -/
theorem IsHandleCut.spheresBoundBalls (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hb : SpheresBoundBalls {x | 0 < h x}) : SpheresBoundBalls {x | 0 < h₁ x} := by
  intro U f hU hf hreg hsub hsph
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    hb U f hU hf hreg (hsub.trans fun x hx => hc.pos_of_pos he hx) hsph
  refine ⟨Φ, h1, h2, h3, h4, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_contra hle
  have hq1 : q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hq).lt_of_ne fun heq => hle (hsub (h4.superset
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq)))))
  obtain ⟨C, hC, hxC, hC₁, y, hy, hy0⟩ :=
    exists_preconnected_to_edge hc he (h5 (mem_image_of_mem _ hq)) (not_lt.1 hle)
  have hsrc : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ Φ.target := fun s => h3 ▸ subset_univ s
  have hball : IsOpen (Φ.symm '' ball 0 1) :=
    Φ.symm.isOpen_image_of_subset_source isOpen_ball (hsrc _)
  have hclosed : IsClosed (Φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (Φ.continuousOn_symm.mono (hsrc _))).isClosed
  have hcover : C ⊆ Φ.symm '' ball 0 1 ∪ (Φ.symm '' closedBall 0 1)ᶜ := fun z hz =>
    or_iff_not_imp_right.2 fun hzc => by
      obtain ⟨w, hw, rfl⟩ := not_not.1 hzc
      exact ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun heq =>
        (hC₁ _ hz).not_gt (hsub (h4.superset
          (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq))))), rfl⟩
  have hin := hC.subset_left_of_subset_union hball hclosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcover
    ⟨_, hxC, mem_image_of_mem _ hq1⟩
  exact (h5 (image_mono ball_subset_closedBall (hin hy)) : 0 < h y).ne' hy0

end Canon.Chartwise
