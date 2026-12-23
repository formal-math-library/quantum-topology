/-
Surgery along a sphere that bounds a ball.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Published5.RicciSurgery.Capped

/-!
# Surgery along a sphere that bounds a ball

* `Published5.exists_isCapped_restrict`: if a three-manifold is cut along the unit sphere in some
  coordinates and the outside is kept, then gluing in a ball gives it back.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace

namespace Published5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- If `M` is cut along the unit sphere in some coordinates `f` and the outside is kept, then gluing
in a ball gives `M` back. The neck and the ball have the coordinates `f`. -/
theorem exists_isCapped_restrict (ι : Type*) [Unique ι] {ρ : ℝ} (hρ : 1 < ρ)
    {f : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hf : f ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hfρ : ball 0 ρ ⊆ f.target) :
    ∃ (K : Opens M) (e c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
      (K : Set M)ᶜ = f.symm '' closedBall 0 1 ∧
        (⇑e = f ∧ ⇑e.symm = f.symm ∧ e.source ⊆ f.source) ∧ ⇑c.symm = f.symm ∧
          RicciSurgery.IsCapped ρ (fun _ : ι => e) (Subtype.val : K → M) fun _ => c := by
  have hs : closedBall 0 1 ⊆ f.target := (closedBall_subset_ball hρ).trans hfρ
  let K : Opens M := ⟨(f.symm '' closedBall 0 1)ᶜ, ((isCompact_closedBall _ _).image_of_continuousOn
    (f.continuousOn_symm.mono hs)).isClosed.isOpen_compl⟩
  have hK : (K : Set M)ᶜ = f.source ∩ f ⁻¹' closedBall 0 1 :=
    (compl_compl _).trans (f.symm_image_eq_source_inter_preimage hs)
  -- the coordinates `f` on the preimage of an open set
  have hr {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsOpen A) (hAρ : A ⊆ ball 0 ρ) :
      ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ⇑e = f ∧ ⇑e.symm = f.symm ∧
        e.source = f.source ∩ f ⁻¹' A ∧ e.target = A := by
    have ho := f.isOpen_inter_preimage hA
    have hsource : (f.restr (f.source ∩ f ⁻¹' A)).source = f.source ∩ f ⁻¹' A := by
      rw [f.restr_source' _ ho, ← inter_assoc, inter_self]
    refine ⟨_, restr_mem_maximalAtlas _ hf ho, rfl, rfl, hsource, ?_⟩
    rw [← OpenPartialHomeomorph.image_source_eq_target, hsource,
      ← f.symm_image_eq_source_inter_preimage (hAρ.trans hfρ)]
    exact f.toPartialEquiv.image_symm_image_of_subset_target (hAρ.trans hfρ)
  obtain ⟨e, he, hef, hef', hes, het⟩ :=
    hr (isOpen_ball.sdiff (isClosed_closedBall (ε := ρ⁻¹))) sdiff_subset
  obtain ⟨c, hc, hcf, hcf', hcs, hct⟩ := hr isOpen_ball subset_rfl
  have hmem (x : M) (hx : x ∈ f.source) : x ∈ K ↔ 1 < ‖f x‖ := by
    rw [← not_iff_not, not_lt, ← mem_closedBall_zero_iff]
    exact (Set.ext_iff.1 hK x).trans (and_iff_right hx)
  have hfr (x : M) (hx : x ∈ f.source) : x ∈ frontier (K : Set M) ↔ f x ∈ sphere 0 1 := by
    have himage : f.IsImage K (closedBall 0 1)ᶜ := fun y hy => by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      exact (hmem y hy).symm
    rw [← himage.frontier hx, frontier_compl, frontier_closedBall _ one_ne_zero]
  refine ⟨K, e, c, compl_compl _, ⟨hef, hef', hes.subset.trans inter_subset_left⟩, hcf', hρ,
    fun _ => he, fun _ => het, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ x hx => ?_, ?_, Manifold.isLocalDiffeomorph_subtype_val K, Subtype.val_injective,
    fun _ => hc, fun _ => hct, fun _ x hx => ?_, ?_⟩
  · rw [hef]
    exact hmem x (hes ▸ hx).1
  · rw [iUnion_const, hes, hef]
    refine Subset.antisymm (fun x hx => ?_) fun x hx => (hfr x hx.1.1).2 hx.2
    have hxK := hK.subset (K.isOpen.frontier_eq.subset hx).2
    have h1 := (hfr x hxK.1).1 hx
    refine ⟨⟨hxK.1, sphere_subset_closedBall.trans (closedBall_subset_ball hρ) h1, fun h => ?_⟩, h1⟩
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 h1] at h
    exact (inv_lt_one_of_one_lt₀ hρ).not_ge h
  · rw [hes] at hx
    rw [hcs, hcf, hef]
    exact ⟨⟨hx.1, hx.2.1⟩, rfl⟩
  · rw [Subtype.range_val, iUnion_const, hcs, hcf, hK, inter_assoc, ← preimage_inter,
      inter_eq_self_of_subset_right (closedBall_subset_ball hρ)]

end Published5
