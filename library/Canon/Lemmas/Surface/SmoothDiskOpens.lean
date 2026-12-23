/-
Curves which bound a smooth disc of a surface and lie in an open subset of it.
-/
import Canon.Lemmas.Surface.SmoothRelMulticurveComponents

/-!
# Smooth discs and open subsets of a surface

Let `V` be an open subset of a surface `F` such that every point outside `V` can be joined to a
boundary point of `F` by a connected set which misses `V`; for instance the complement of a
finite union of arcs which end on the boundary.  A curve in `V` which bounds a smooth disc of `F`
bounds a smooth disc of `V`: the disc lies in the interior of `F` and its rim lies in `V`, so a
connected set which misses `V` and reaches the boundary of `F` cannot enter the disc.

## Main result

* `Surface.BoundsSmoothDisk.of_image_val`: a subset of `V` whose image in `F` bounds a smooth
  disc of `F` bounds a smooth disc of `V`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

open Skein Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Smooth discs in an open subset.**  Let `V` be an open subset of the surface `F` such that
every point outside `V` lies in a connected set which misses `V` and contains a point which is
not an interior point of `F`.  If the image in `F` of a subset `K` of `V` bounds a smooth disc
of `F`, then `K` bounds a smooth disc of `V`. -/
theorem BoundsSmoothDisk.of_image_val {V : TopologicalSpace.Opens F} {K : Set V}
    (h : BoundsSmoothDisk (Subtype.val '' K : Set F))
    (hV : ∀ x : F, x ∉ V → ∃ S : Set F, IsPreconnected S ∧ x ∈ S ∧ (∀ z ∈ S, z ∉ V) ∧
      ∃ y ∈ S, ¬ (𝓡∂ 2).IsInteriorPoint y) : BoundsSmoothDisk K := by
  obtain ⟨e, he, he', hball, hC⟩ := h
  -- the rim of the disc lies in `V`
  have hsphere : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, e.symm v ∈ V := by
    intro v hv
    have h1 : e.symm v ∈ Subtype.val '' K := by
      rw [hC]
      exact ⟨v, hv, rfl⟩
    obtain ⟨z, -, hz⟩ := h1
    rw [← hz]
    exact z.2
  -- hence so does the disc
  have hD : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, e.symm v ∈ V := by
    intro v hv
    by_contra hx
    obtain ⟨S, hS, hxS, hSV, y, hyS, hy⟩ := hV _ hx
    have hDc : IsCompact (e.symm '' Metric.closedBall 0 1) :=
      (isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn_symm.mono hball)
    have hO₁ : IsOpen (e.symm '' Metric.ball 0 1) :=
      e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
        (Metric.ball_subset_closedBall.trans hball)
    have hSD : ∀ z ∈ S, z ∈ e.symm '' Metric.closedBall 0 1 →
        z ∈ e.symm '' Metric.ball 0 1 := by
      rintro z hzS ⟨u, hu, rfl⟩
      rcases (Metric.mem_closedBall.1 hu).eq_or_lt with h1 | h1
      · exact absurd (hsphere u (Metric.mem_sphere.2 h1)) (hSV _ hzS)
      · exact ⟨u, Metric.mem_ball.2 h1, rfl⟩
    have hcover : S ⊆ e.symm '' Metric.ball 0 1 ∪ (e.symm '' Metric.closedBall 0 1)ᶜ := by
      intro z hz
      by_cases hzD : z ∈ e.symm '' Metric.closedBall 0 1
      · exact Or.inl (hSD z hz hzD)
      · exact Or.inr hzD
    have hyD : y ∉ e.symm '' Metric.closedBall 0 1 := by
      rintro ⟨u, hu, rfl⟩
      exact hy (isInteriorPoint_of_isSmoothChart ⟨he, he'⟩ (e.map_target (hball hu)))
    obtain ⟨z, -, hz1, hz2⟩ := hS _ _ hO₁ hDc.isClosed.isOpen_compl hcover
      ⟨_, hxS, hSD _ hxS ⟨v, hv, rfl⟩⟩ ⟨y, hyS, hyD⟩
    exact hz2 (image_mono Metric.ball_subset_closedBall hz1)
  -- the coordinates of the disc, restricted to `V`
  have hne : Nonempty V := ⟨⟨e.symm 0, hD 0 (Metric.mem_closedBall_self zero_le_one)⟩⟩
  have htgt : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      v ∈ (e.subtypeRestr hne).target := by
    intro v hv
    have h2 := e.map_subtype_source hne (x := ⟨e.symm v, hD v hv⟩) (e.map_target (hball hv))
    rwa [e.right_inv (hball hv)] at h2
  refine ⟨e.subtypeRestr hne, ?_, ?_, htgt, ?_⟩
  · rw [e.subtypeRestr_source]
    exact he.comp contMDiff_subtype_val.contMDiffOn fun x hx => hx
  · intro v hv
    refine (ContMDiffWithinAt.subtypeVal_comp_iff V _ _ _).1 ?_
    have h1 : ContMDiffWithinAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (e.subtypeRestr hne).target v :=
      (he' v (e.subtypeRestr_target_subset hne hv)).mono (e.subtypeRestr_target_subset hne)
    exact h1.congr (fun w hw => e.subtypeRestr_symm_apply hne hw)
      (e.subtypeRestr_symm_apply hne hv)
  · apply image_injective.2 Subtype.val_injective
    rw [hC, image_image]
    exact image_congr fun v hv =>
      (e.subtypeRestr_symm_apply hne (htgt v (Metric.sphere_subset_closedBall hv))).symm

end Surface
