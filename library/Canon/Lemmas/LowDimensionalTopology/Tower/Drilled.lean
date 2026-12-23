/-
A piece of space with an open solid torus drilled out of its interior.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SphereExterior

/-!
# Drilled pieces

An open solid torus whose closure lies in the interior of a compact connected manifold `X` of
space is removed.  What is left is a compact connected manifold whose frontier is that of `X` and
the torus; if `X` is irreducible and the core of the solid torus is not null-homotopic in `X`, so
is what is left: a ball of `X` with sphere off the solid torus cannot hold the core.

## Main results

* `LowDimensionalTopology.Tower.isTopologicalManifold_drilled`, `LowDimensionalTopology.Tower.isConnected_drilled`.
* `LowDimensionalTopology.Tower.frontier_drilled`, `LowDimensionalTopology.Tower.frontier_tori_drilled`.
* `LowDimensionalTopology.Tower.isIrreducible_drilled`.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {τ : SolidTori 1}

/-- The torus round the drilled solid torus. -/
theorem frontier_openSet_eq : frontier τ.openSet = τ.map 0 '' (univ ×ˢ sphere 0 1) := by
  rw [SolidTori.frontier_openSet]
  ext
  simp [Fin.exists_fin_one]

/-- The solid torus has no point on the frontier of the piece. -/
theorem disjoint_frontier_closure_openSet (hτ : closure τ.openSet ⊆ interior X) :
    Disjoint (frontier X) (closure τ.openSet) :=
  disjoint_left.2 fun _ hx hxτ => hx.2 (hτ hxτ)

/-- **The frontier.** -/
theorem frontier_drilled (hX : IsClosed X) (hτ : closure τ.openSet ⊆ interior X) :
    frontier (X \ τ.openSet) = frontier X ∪ frontier τ.openSet := by
  have hY : IsClosed (X \ τ.openSet) := hX.inter τ.isOpen_openSet.isClosed_compl
  have hi : interior (X \ τ.openSet) = interior X ∩ (closure τ.openSet)ᶜ := by
    rw [Set.sdiff_eq, interior_inter, interior_compl]
  rw [hY.frontier_eq, hi, τ.isOpen_openSet.frontier_eq, hX.frontier_eq]
  ext x
  have h := @hτ x
  have h' := @subset_closure _ _ τ.openSet x
  have h'' := @interior_subset _ _ X x
  simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]
  tauto

/-- **What is left is a manifold.** -/
theorem isTopologicalManifold_drilled (hman : TopManifold.IsTopologicalManifold 3 X)
    (hτ : closure τ.openSet ⊆ interior X) :
    TopManifold.IsTopologicalManifold 3 ↥(X \ τ.openSet) := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun y => ?_
  by_cases hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ closure τ.openSet
  · obtain ⟨Φ, hΦ⟩ := τ.exists_chart ⟨y, y.2.2⟩
    let U : Set ↥(X \ τ.openSet) := Subtype.val ⁻¹' interior X
    have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
    let j : U → ↥τ.openSetᶜ := fun u => ⟨u.1.1, u.1.2.2⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _) continuous_subtype_val ?_, ?_⟩
      · show IsEmbedding ((Subtype.val : ↥(X \ τ.openSet) → _) ∘ (Subtype.val : U → _))
        exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      convert (isOpen_interior (s := X)).preimage (continuous_subtype_val (p := (· ∈ τ.openSetᶜ)))
      ext z
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hz => ⟨⟨⟨z.1, interior_subset hz, z.2⟩, hz⟩, rfl⟩⟩
    have : Nonempty U := ⟨⟨y, hτ hy⟩⟩
    refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      ((hj.toOpenPartialHomeomorph j).trans Φ), ?_⟩
    have he : (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm y = ⟨y, hτ hy⟩ :=
      (hU.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph_left_inv (x := ⟨y, hτ hy⟩)
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨⟨y, hτ hy⟩, mem_univ _, rfl⟩, ?_⟩
    rw [mem_preimage, he, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hΦ⟩
  · let U : Set ↥(X \ τ.openSet) := Subtype.val ⁻¹' (closure τ.openSet)ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
    let j : U → X := fun u => ⟨u.1.1, u.1.2.1⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.of_comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _) continuous_subtype_val ?_, ?_⟩
      · show IsEmbedding ((Subtype.val : ↥(X \ τ.openSet) → _) ∘ (Subtype.val : U → _))
        exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      convert (isClosed_closure (s := τ.openSet)).isOpen_compl.preimage
        (continuous_subtype_val (p := (· ∈ X)))
      ext z
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2,
        fun hz => ⟨⟨⟨z.1, z.2, fun h => hz (subset_closure h)⟩, hz⟩, rfl⟩⟩
    obtain ⟨Φ, hΦ⟩ := hman.exists_halfSpace_chart ⟨y, y.2.1⟩
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      ((hj.toOpenPartialHomeomorph j).trans Φ), ?_⟩
    have he : (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm y = ⟨y, hy⟩ :=
      (hU.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph_left_inv (x := ⟨y, hy⟩)
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨⟨y, hy⟩, mem_univ _, rfl⟩, ?_⟩
    rw [mem_preimage, he, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_univ _, hΦ⟩

/-- **What is left is connected.** -/
theorem isConnected_drilled (hX : IsClosed X) (hconn : IsConnected X)
    (hτ : closure τ.openSet ⊆ interior X) : IsConnected (X \ τ.openSet) := by
  have hY : IsClosed (X \ τ.openSet) := hX.inter τ.isOpen_openSet.isClosed_compl
  have hF : frontier τ.openSet ⊆ X \ τ.openSet := fun x hx =>
    ⟨interior_subset (hτ (frontier_subset_closure hx)), fun h =>
      (τ.isOpen_openSet.frontier_eq ▸ hx : x ∈ closure τ.openSet \ τ.openSet).2 h⟩
  have hFp : IsPreconnected (frontier τ.openSet) := by
    rw [frontier_openSet_eq]
    exact τ.isPreconnected_torus 0
  have hFne : (frontier τ.openSet).Nonempty := by
    rw [frontier_openSet_eq]
    exact ⟨_, mem_image_of_mem _ ((mk_mem_prod (mem_univ (1 : Circle))
      (mem_sphere_zero_iff_norm.2 norm_one : (1 : ℂ) ∈ sphere 0 1)))⟩
  refine ⟨hFne.mono hF, isPreconnected_closed_iff.2 fun u v hu hv hcov hnu hnv => ?_⟩
  by_contra hemp
  -- the torus lies in one of the two parts
  wlog hFu : frontier τ.openSet ⊆ u generalizing u v with H
  · refine H v u hv hu (union_comm u v ▸ hcov) hnv hnu (by rwa [inter_comm v u]) fun x hx => ?_
    refine (hcov (hF hx)).resolve_left fun hxu => hFu fun z hz => (hcov (hF hz)).resolve_right
      fun hzv => hemp ?_
    obtain ⟨w, hw, hwuv⟩ := isPreconnected_closed_iff.1 hFp u v hu hv (hF.trans hcov)
      ⟨x, hx, hxu⟩ ⟨z, hz, hzv⟩
    exact ⟨w, hF hw, hwuv⟩
  obtain ⟨x, hxX, hx⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected
    ((X \ τ.openSet) ∩ u ∪ closure τ.openSet) ((X \ τ.openSet) ∩ v)
    ((hY.inter hu).union isClosed_closure) (hY.inter hv)
    (fun x hx => by
      by_cases hxτ : x ∈ τ.openSet
      · exact Or.inl (Or.inr (subset_closure hxτ))
      · exact (hcov ⟨hx, hxτ⟩).imp (fun h => Or.inl ⟨⟨hx, hxτ⟩, h⟩) fun h => ⟨⟨hx, hxτ⟩, h⟩)
    (hnu.mono fun x hx => ⟨hx.1.1, Or.inl hx⟩) (hnv.mono fun x hx => ⟨hx.1.1, hx⟩)
  rcases hx.1 with h | h
  · exact hemp ⟨x, h.1, h.2, hx.2.2⟩
  · exact hemp ⟨x, hx.2.1, hFu (τ.isOpen_openSet.frontier_eq ▸
      (⟨h, hx.2.1.2⟩ : x ∈ closure τ.openSet \ τ.openSet)), hx.2.2⟩

/-- **The components of the frontier are tori.** -/
theorem frontier_tori_drilled (hX : IsClosed X) (hτ : closure τ.openSet ⊆ interior X)
    (htori : ∀ x ∈ frontier X,
      Nonempty (connectedComponentIn (frontier X) x ≃ₜ Circle × Circle))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ frontier (X \ τ.openSet)) :
    Nonempty (connectedComponentIn (frontier (X \ τ.openSet)) x ≃ₜ Circle × Circle) := by
  rw [frontier_drilled hX hτ] at hx ⊢
  have hd : Disjoint (frontier X) (frontier τ.openSet) :=
    (disjoint_frontier_closure_openSet hτ).mono_right frontier_subset_closure
  have key : ∀ {A B : Set (EuclideanSpace ℝ (Fin 3))}, IsClosed A → IsClosed B → Disjoint A B →
      ∀ {z}, z ∈ A → connectedComponentIn (A ∪ B) z = connectedComponentIn A z := by
    intro A B hA hB hAB z hz
    refine Subset.antisymm ?_ (connectedComponentIn_mono _ subset_union_left)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hz)) fun w hw => ?_
    refine (connectedComponentIn_subset _ _ hw).resolve_right fun hwB => ?_
    obtain ⟨u, -, huA, huB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      A B hA hB (connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn (Or.inl hz), hz⟩
      ⟨w, hw, hwB⟩
    exact disjoint_left.1 hAB huA huB
  rcases hx with h | h
  · rw [key isClosed_frontier isClosed_frontier hd h]
    exact htori x h
  · rw [union_comm, key isClosed_frontier isClosed_frontier hd.symm h]
    exact τ.frontier_component h

/-- **What is left is irreducible.** -/
theorem isIrreducible_drilled (hirr : Manifold3.IsIrreducible X)
    (hτ : closure τ.openSet ⊆ interior X) {γ : C(Circle, X)}
    (hγ : ∀ z, (γ z : EuclideanSpace ℝ (Fin 3)) ∈ τ.openSet) (hnull : ¬ γ.Nullhomotopic) :
    Manifold3.IsIrreducible ↥(X \ τ.openSet) := by
  intro c hc
  have hcE : IsOpenEmbedding fun q => (c q).1 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact Manifold3.isOpenEmbedding_of_continuous_of_injective (F := (EuclideanSpace ℝ (Fin 3))) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X := fun q => ⟨(c q).1, (c q).2.1⟩
  have hd : IsOpenEmbedding d := by
    have hdc : Continuous d := (continuous_subtype_val.comp hc.continuous).subtype_mk _
    refine ⟨IsEmbedding.of_comp hdc continuous_subtype_val hcE.isEmbedding, ?_⟩
    convert hcE.isOpen_range.preimage (continuous_subtype_val (p := (· ∈ X)))
    ext z
    exact ⟨fun ⟨q, hq⟩ => ⟨q, hq ▸ rfl⟩, fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  obtain ⟨f, hf, hfo, hfS⟩ := hirr d hd
  -- the open solid torus in the piece is off the sphere, hence off the ball
  let D : Set X := Subtype.val ⁻¹' τ.openSet
  have hD : IsPreconnected D := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_closure.trans (hτ.trans
      interior_subset))]
    rw [show τ.openSet = τ.openPart 0 by ext; simp [SolidTori.openSet, Fin.exists_fin_one]]
    exact τ.isPreconnected_openPart 0
  have hDS : Disjoint D (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) := by
    rw [hfS, disjoint_left]
    rintro p hp ⟨s, rfl⟩
    exact (c (s, 0)).2.2 hp
  have hout : Disjoint D (range f) := by
    refine (Manifold3.subset_image_or_disjoint_range hf hfo hD hDS).resolve_left fun hin => ?_
    have hin' : ∀ z, γ z ∈ range f := fun z => image_subset_range _ _ (hin (hγ z))
    let e := hf.toHomeomorph
    let g : C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨fun z => e.symm ⟨γ z, hin' z⟩, by fun_prop⟩
    have hfg : (⟨f, hf.continuous⟩ : C(_, X)).comp g = γ := ContinuousMap.ext fun z =>
      congrArg Subtype.val (e.apply_symm_apply ⟨γ z, hin' z⟩)
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have hg : g.Nullhomotopic := (id_nullhomotopic _).comp_left g
    exact hnull (hfg ▸ hg.comp_right _)
  have hsub : ∀ x, (f x : EuclideanSpace ℝ (Fin 3)) ∈ X \ τ.openSet :=
    fun x => ⟨(f x).2, fun h => disjoint_left.1 hout h (mem_range_self x)⟩
  refine ⟨fun x => ⟨(f x).1, hsub x⟩, IsEmbedding.of_comp
    ((continuous_subtype_val.comp hf.continuous).subtype_mk _) continuous_subtype_val
    (show IsEmbedding (Subtype.val ∘ f) from IsEmbedding.subtypeVal.comp hf), ?_, ?_⟩
  · obtain ⟨W, hW, hW'⟩ := isOpen_induced_iff.1 hfo
    convert hW.preimage (continuous_subtype_val (p := (· ∈ X \ τ.openSet))) using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hW'.symm.subset (mem_image_of_mem f hx) :)
    · intro hy
      obtain ⟨x, hx, hxy⟩ := hW'.subset (show (⟨y.1, y.2.1⟩ : X) ∈ Subtype.val ⁻¹' W from hy)
      exact ⟨x, hx, Subtype.ext (congrArg Subtype.val hxy :)⟩
  · have h := congrArg (Subtype.val '' ·) hfS
    simp only [image_image, ← range_comp] at h
    apply Subtype.val_injective.image_injective
    rw [image_image, ← range_comp]
    exact h

end LowDimensionalTopology.Tower

end
