import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComplementaryDisc

/-!
# Discs in a surface that lies in a space

A disc map into a subset with plane charts is one of the subset. A connected set in the subset
that misses the rim lies inside the disc or outside it, and in a component that is a sphere the
disc has a complementary disc.

## Main results

* `Canon.IsDiscMap.exists_codRestrict`, `Canon.IsDiscMap.exists_isOpen_inter_eq`
* `Canon.IsDiscMap.subset_image_ball_of_meets`,
  `Canon.IsDiscMap.subset_or_disjoint_of_disjoint_rim`
* `Canon.IsDiscMap.exists_compl_of_sphere`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon.IsDiscMap

variable {N : Type*} [TopologicalSpace N] {X : Set N} {f : ℂ → N}

/-- A disc map into a subset is a disc map of the subset. -/
theorem exists_codRestrict (hf : IsDiscMap f) (hm : MapsTo f (closedBall 0 1) X) :
    ∃ g : ℂ → X, IsDiscMap g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) = f z := by
  classical
  set g : ℂ → X := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then ⟨f z, hm h⟩
    else ⟨f 0, hm (mem_closedBall_self zero_le_one)⟩
  have hg : ∀ z ∈ closedBall (0 : ℂ) 1, (g z : N) = f z := fun z hz => by simp only [g, dif_pos hz]
  exact ⟨g, ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hf.continuousOn.congr hg),
    fun z hz w hw h => hf.injOn hz hw (by rw [← hg z hz, ← hg w hw, h])⟩, hg⟩

/-- The inside of a disc with the inside in a surface is cut out of it by an open set. -/
theorem exists_isOpen_inter_eq_of_ball (hf : IsDiscMap f) (hX : HasPlaneCharts X)
    (hball : MapsTo f (ball 0 1) X) : ∃ O, IsOpen O ∧ X ∩ O = f '' ball 0 1 := by
  classical
  set f' : ℂ → X := fun z => if h : z ∈ ball (0 : ℂ) 1 then ⟨f z, hball h⟩
    else ⟨f 0, hball (mem_ball_self one_pos)⟩
  have hf' : ∀ z ∈ ball (0 : ℂ) 1, (f' z : N) = f z := fun z hz => by simp only [f', dif_pos hz]
  have hop : IsOpen (f' '' ball 0 1) := isOpen_image_of_planeCharts hasPlaneCharts_plane hX
    isOpen_ball (IsInducing.subtypeVal.continuousOn_iff.2
      ((hf.continuousOn.mono ball_subset_closedBall).congr hf'))
    fun z hz w hw h => hf.injOn (ball_subset_closedBall hz) (ball_subset_closedBall hw)
      (by rw [← hf' z hz, ← hf' w hw, h])
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hop
  refine ⟨O, hO, ?_⟩
  rw [← Subtype.image_preimage_coe, hOe, image_image]
  exact image_congr hf'

/-- The inside of a disc in the surface is cut out of the surface by an open set. -/
theorem exists_isOpen_inter_eq (hf : IsDiscMap f) (hX : HasPlaneCharts X)
    (hm : MapsTo f (closedBall 0 1) X) : ∃ O, IsOpen O ∧ X ∩ O = f '' ball 0 1 :=
  hf.exists_isOpen_inter_eq_of_ball hX (hm.mono_left ball_subset_closedBall)

variable [T2Space N]

/-- A connected set of the surface that misses the rim and meets the disc lies inside it. -/
theorem subset_image_ball_of_meets (hf : IsDiscMap f) (hX : HasPlaneCharts X)
    (hball : MapsTo f (ball 0 1) X) {C : Set N} (hC : IsPreconnected C) (hCX : C ⊆ X)
    (hd : Disjoint C (f '' sphere 0 1)) (hne : (C ∩ f '' closedBall 0 1).Nonempty) :
    C ⊆ f '' ball 0 1 := by
  obtain ⟨O, hO, hOe⟩ := hf.exists_isOpen_inter_eq_of_ball hX hball
  have hin : ∀ x ∈ C, x ∈ f '' closedBall 0 1 → x ∈ f '' ball 0 1 := fun x hx hxg => by
    rw [← ball_union_sphere, image_union] at hxg
    exact hxg.resolve_right (disjoint_left.1 hd hx)
  obtain ⟨x, hx, hxg⟩ := hne
  intro y hy
  by_contra hyb
  obtain ⟨z, hz, hzO, hzc⟩ := hC O _ hO hf.isCompact_image.isClosed.isOpen_compl
    (fun z hz => (em (z ∈ f '' closedBall 0 1)).imp (fun h => (hOe.ge (hin z hz h)).2) id)
    ⟨x, hx, (hOe.ge (hin x hx hxg)).2⟩ ⟨y, hy, fun h => hyb (hin y hy h)⟩
  exact hzc (image_mono ball_subset_closedBall (hOe.le ⟨hCX hz, hzO⟩))

/-- A connected set in the surface that misses the rim lies inside the disc or outside it. -/
theorem subset_or_disjoint_of_disjoint_rim (hf : IsDiscMap f) (hX : HasPlaneCharts X)
    (hm : MapsTo f (closedBall 0 1) X) {C : Set N} (hC : IsPreconnected C) (hCX : C ⊆ X)
    (hd : Disjoint C (f '' sphere 0 1)) :
    C ⊆ f '' ball 0 1 ∨ Disjoint C (f '' closedBall 0 1) :=
  (C ∩ f '' closedBall 0 1).eq_empty_or_nonempty.symm.imp
    (hf.subset_image_ball_of_meets hX (hm.mono_left ball_subset_closedBall) hC hCX hd)
    disjoint_iff_inter_eq_empty.2

omit [T2Space N] in
/-- In a component that is a sphere a disc has a complementary disc. -/
theorem exists_compl_of_sphere (hf : IsDiscMap f) (hm : MapsTo f (closedBall 0 1) X)
    (hK : Nonempty (connectedComponentIn X (f 0) ≃ₜ TwoSphere)) :
    ∃ G : ℂ → N, IsDiscMap G ∧ MapsTo G (closedBall 0 1) (connectedComponentIn X (f 0)) ∧
      G '' sphere 0 1 = f '' sphere 0 1 ∧
      G '' ball 0 1 = connectedComponentIn X (f 0) \ f '' closedBall 0 1 := by
  obtain ⟨e⟩ := hK
  have hfK : MapsTo f (closedBall 0 1) (connectedComponentIn X (f 0)) :=
    mapsTo_iff_image_subset.2 (hf.isPreconnected_image.subset_connectedComponentIn
      (mem_image_of_mem f (mem_closedBall_self zero_le_one)) hm.image_subset)
  obtain ⟨g, hg, hgf⟩ := hf.exists_codRestrict hfK
  have hge : IsDiscMap (e ∘ g) :=
    ⟨e.continuous.comp_continuousOn hg.continuousOn, e.injective.comp_injOn hg.injOn⟩
  obtain ⟨H, hH, hHs, hHb⟩ := hge.exists_compl
  have himg : ∀ S ⊆ closedBall (0 : ℂ) 1,
      (fun y => ((e.symm y : connectedComponentIn X (f 0)) : N)) '' ((e ∘ g) '' S) = f '' S :=
    fun S hS => by
    rw [← image_comp]
    refine image_congr fun z hz => ?_
    show ((e.symm (e (g z)) : connectedComponentIn X (f 0)) : N) = f z
    rw [e.symm_apply_apply, hgf z (hS hz)]
  refine ⟨fun z => (e.symm (H z) : N), ⟨continuous_subtype_val.comp_continuousOn
      (e.symm.continuous.comp_continuousOn hH.continuousOn),
      (Subtype.val_injective.comp e.symm.injective).comp_injOn hH.injOn⟩,
    fun z _ => (e.symm (H z)).2, ?_, ?_⟩
  · rw [← image_image (fun y => ((e.symm y : connectedComponentIn X (f 0)) : N)) H, hHs,
      himg _ sphere_subset_closedBall]
  · rw [← image_image (fun y => ((e.symm y : connectedComponentIn X (f 0)) : N)) H, hHb,
      ← himg _ subset_rfl]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(e.symm y).2, fun ⟨y', hy', e'⟩ =>
        hy (e.symm.injective (Subtype.ext e') ▸ hy')⟩
    · rintro ⟨hx, hxn⟩
      refine ⟨e ⟨x, hx⟩, fun h => hxn ⟨_, h, ?_⟩, ?_⟩ <;> simp

end Canon.IsDiscMap

end
