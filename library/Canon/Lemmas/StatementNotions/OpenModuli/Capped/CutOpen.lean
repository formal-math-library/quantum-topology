/-
Cut systems of surfaces with ends.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutCompact
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Push

/-!
# Cut systems of surfaces with ends

A surface with ends is a compact surface without half discs. A cut system of the compact surface is
moved off these half discs. It is then a cut system of the surface with ends, as removing half discs
does not change the homotopy type of a piece.

## Main results

* `StatementNotions.OpenModuli.IsEnds.exists_isCutSystem`: the cut system.
-/

open Set Filter Function Metric Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T] {ι : Type*}

/-- A strip of a surface in an open part is a strip of this part. -/
theorem Strip.exists_map_eq {f : S → T} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hfi : Injective f) (κ : Strip T) (h : range κ.toFun ⊆ range f) :
    ∃ κ' : Strip S, κ'.map hf hfi = κ := by
  choose g hg using fun z => h (mem_range_self z)
  have hfg : f ∘ g = κ.toFun := funext hg
  have hgc : Continuous g :=
    (isOpenEmbedding_of_isLocalDiffeomorph hf hfi).isInducing.continuous_iff.2
      (hfg ▸ κ.isLocalDiffeomorph.contMDiff.continuous)
  exact ⟨⟨g, fun z => .of_comp_left hgc.continuousAt (hf _) (hfg ▸ κ.isLocalDiffeomorph z),
    fun z w hzw => κ.injective (hfg ▸ congrArg f hzw)⟩, Strip.ext hfg⟩

/-- The image of a cut system under a diffeomorphism. -/
theorem IsCutSystem.map_diffeomorph [T2Space S] [Finite ι] {κ : ι → Strip S} (h : IsCutSystem κ)
    (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) :
    IsCutSystem fun i => (κ i).map Φ.isLocalDiffeomorph Φ.injective := by
  have h1 : (⋃ i, range ((κ i).map Φ.isLocalDiffeomorph Φ.injective).arc.1)ᶜ =
      Φ '' (⋃ i, range (κ i).arc.1)ᶜ := by
    rw [image_compl_eq (f := Φ) Φ.bijective, image_iUnion]
    exact congrArg compl (iUnion_congr fun i => range_arc_map _ _ _)
  refine ⟨fun i j hij => ?_, fun x hx => ?_⟩
  · beta_reduce
    rw [range_arc_map, range_arc_map]
    exact (disjoint_image_iff Φ.injective).2 (h.disjoint hij)
  · obtain ⟨y, hy, rfl⟩ := h1.le hx
    have h2 := connectedComponentIn_image_union Φ.toHomeomorph.isOpenEmbedding
      (isClosed_iUnion_arc κ).isOpen_compl isOpen_empty (disjoint_empty _) hy
    rw [union_empty] at h2
    rw [h1]
    refine h2 ▸ ?_
    exact (Φ.toHomeomorph.isEmbedding.isSimplyConnected_image).2 (h.simplyConnected y hy)

/-- The points of norm at most `R` of the half plane are connected. -/
theorem isPreconnected_halfPlane (R : ℝ) :
    IsPreconnected {y : EuclideanHalfSpace 2 | ‖y.1‖ ≤ R} := by
  have h : {y : EuclideanHalfSpace 2 | ‖y.1‖ ≤ R} =
      (𝓡∂ 2).symm '' (closedBall 0 R ∩ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) := by
    ext y
    constructor
    · exact fun hy => ⟨y.1, ⟨mem_closedBall_zero_iff.2 hy, y.2⟩, (𝓡∂ 2).left_inv y⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ofPred_eq, HalfSpace.val_symm hv.2]
      exact mem_closedBall_zero_iff.1 hv.1
  rw [h]
  refine ((convex_closedBall 0 R).inter ?_).isPreconnected.image _
    (𝓡∂ 2).continuous_symm.continuousOn
  exact convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.isLinear 0

/-- A cut system of a capped surface that avoids the half discs of radius `4` is one of the surface
without the half discs of radius `1`. -/
theorem CappedSurface.exists_isCutSystem_opened {ι' : Type} [Finite ι'] {M : CappedSurface ι'}
    {j : S → M.carrier} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j)
    (hr : range j = M.opened)
    {κ : ι → Strip M.carrier} (h : IsCutSystem κ)
    (hκ : ∀ i a y, ‖y.1‖ ≤ 4 → M.cap a y ∉ range (κ i).toFun) :
    ∃ κ' : ι → Strip S, IsCutSystem κ' := by
  have h1 : ∀ i, range (κ i).toFun ⊆ range j := fun i x hx => by
    rw [hr]
    intro hx'
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.1 hx'
    exact hκ i a y (hy.trans (by norm_num)) hx
  choose κ' hκ' using fun i => (κ i).exists_map_eq hj hji (h1 i)
  have h2 : ∀ i, range (κ i).arc.1 = j '' range (κ' i).arc.1 := fun i => by
    rw [← hκ' i, range_arc_map]
  have h3 : (⋃ i, range (κ' i).arc.1)ᶜ = j ⁻¹' (⋃ i, range (κ i).arc.1)ᶜ := by
    simp_rw [h2, preimage_compl, preimage_iUnion, preimage_image_eq _ hji]
  refine ⟨κ', fun i k hik => ?_, fun x hx => ?_⟩
  · exact (disjoint_image_iff hji).1 (h2 i ▸ h2 k ▸ h.disjoint hik)
  have hjx : j x ∈ (⋃ i, range (κ i).arc.1)ᶜ := h3.le hx
  have hC := h.simplyConnected (j x) hjx
  obtain ⟨e⟩ := M.nonempty_homotopyEquiv_opened
    (W := connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ (j x)) fun a y z hy hz hyC => by
      rw [connectedComponentIn_eq hyC]
      refine ((isPreconnected_halfPlane 4).image (M.cap a)
        (M.isLocalDiffeomorph_cap a).contMDiff.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ hy) ?_ (mem_image_of_mem _ hz)
      rintro _ ⟨w, hw, rfl⟩ hwκ
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hwκ
      exact hκ i a w hw ⟨_, ht⟩
  have h4 : IsSimplyConnected (j ⁻¹' connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ (j x)) := by
    rw [← (isOpenEmbedding_of_isLocalDiffeomorph hj hji).isEmbedding.isSimplyConnected_image,
      image_preimage_eq_inter_range, inter_comm, hr]
    exact e.simplyConnectedSpace
  have h5 : connectedComponentIn (⋃ i, range (κ' i).arc.1)ᶜ x =
      j ⁻¹' connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ (j x) := by
    refine Subset.antisymm ?_ ?_
    · rw [← image_subset_iff]
      refine (isPreconnected_connectedComponentIn.image j
        hj.contMDiff.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem j (mem_connectedComponentIn hx)) ?_
      rw [image_subset_iff, ← h3]
      exact connectedComponentIn_subset _ _
    · refine h4.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn
        (mem_connectedComponentIn hjx) ?_
      rw [h3]
      exact preimage_mono (connectedComponentIn_subset _ _)
  rw [h5]
  exact h4

/-- Every component of a capped surface meets the boundary, if this is so without the half discs. -/
theorem CappedSurface.nonempty_inter_boundary {ι' : Type} (M : CappedSurface ι') {j : S → M.carrier}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hr : range j = M.opened)
    (hS : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) (x : M.carrier) :
    (connectedComponent x ∩ (𝓡∂ 2).boundary M.carrier).Nonempty := by
  by_cases hx : x ∈ M.opened
  · obtain ⟨s, rfl⟩ := hr.ge hx
    obtain ⟨t, ht, htb⟩ := hS s
    exact ⟨j t, hj.contMDiff.continuous.image_connectedComponent_subset s ⟨t, ht, rfl⟩,
      (hj.preimage_boundary (by simp)).ge htb⟩
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    have hz : ((𝓡∂ 2).symm 0 : EuclideanHalfSpace 2).1 = 0 := HalfSpace.val_symm (by simp)
    refine ⟨M.cap i ((𝓡∂ 2).symm 0), ((isPreconnected_halfPlane 1).image (M.cap i)
      (M.isLocalDiffeomorph_cap i).contMDiff.continuous.continuousOn
      ).subset_connectedComponent ⟨y, hy, rfl⟩ ⟨_, by simp [hz], rfl⟩, ?_⟩
    rw [← mem_preimage, (M.isLocalDiffeomorph_cap i).preimage_boundary (by simp),
      euclideanHalfSpace_mem_boundary_iff, hz]
    rfl

/-- **Surfaces with ends have cut systems**, if every component meets the boundary. -/
theorem IsEnds.exists_isCutSystem {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} [Finite ι]
    {R : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S} {e : ι → EuclideanHalfSpace 2 → S}
    (h : IsEnds R o e) (hR : 1 < R)
    (hS : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) :
    ∃ (d : ℕ) (κ : Fin d → Strip S), IsCutSystem κ := by
  obtain ⟨c, hc, hcR⟩ := exists_between hR
  obtain ⟨M, j, hj, hji, -, hr, -⟩ := h.exists_cappedSurface hc hcR
  have hcap : ∀ i, Continuous (M.cap i) := fun i =>
    (M.isLocalDiffeomorph_cap i).contMDiff.continuous
  let z : EuclideanHalfSpace 2 := (𝓡∂ 2).symm 0
  have hz : z.1 = 0 := HalfSpace.val_symm (by simp)
  obtain ⟨d, κ, C, hκ, hC, hCX, hκC⟩ := exists_isCutSystem_of_compactSpace M.orientation
    (M.nonempty_inter_boundary hj hr hS) (finite_range fun i => M.cap i z)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ y : EuclideanHalfSpace 2, ‖y.1‖ ≤ δ → ∀ i, M.cap i y ∉ C := by
    have h1 : ∀ᶠ y in 𝓝 z, ∀ i, M.cap i y ∉ C := eventually_all.2 fun i =>
      (hcap i).continuousAt.eventually_mem (hC.isClosed.isOpen_compl.mem_nhds
        fun hi => disjoint_left.1 hCX hi ⟨i, rfl⟩)
    obtain ⟨U, hU, h2⟩ := mem_nhds_induced Subtype.val z _ |>.1 h1
    rw [hz] at hU
    obtain ⟨δ, hδ, h3⟩ := nhds_basis_closedBall.mem_iff.1 hU
    exact ⟨δ, hδ, fun y hy => h2 (h3 (mem_closedBall_zero_iff.2 hy))⟩
  obtain ⟨P, hP, hP'⟩ := exists_halfPlane_shrink (κ := min 1 (δ / 4)) (r := 4) (R := 5)
    (by positivity) (min_le_left _ _) (by norm_num) (by norm_num)
  obtain ⟨Ψ, hΨ⟩ := M.exists_move P hP'
  obtain ⟨κ', h'⟩ := M.exists_isCutSystem_opened hj hji hr (hκ.map_diffeomorph Ψ.symm)
    fun i a y hy ⟨w, hw⟩ => hδC (P y) (by
      rw [hP y hy, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul (min_le_right _ _) hy (norm_nonneg _) (by positivity)).trans_eq
        (div_mul_cancel₀ δ (by norm_num))) a (hκC i ⟨w, by
      rw [← hΨ, ← hw]
      exact (Ψ.apply_symm_apply _).symm⟩)
  exact ⟨d, κ', h'⟩

end StatementNotions.OpenModuli
