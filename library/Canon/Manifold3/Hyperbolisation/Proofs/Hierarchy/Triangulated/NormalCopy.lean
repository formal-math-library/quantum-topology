/-
Normal copies of the surfaces of a level.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.HyperbolicSupplier
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.MalnormalCusp
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NoProduct

/-!
# Normal copies

A copy inherits from its surface the rim, its essentiality and the orientation of the component.
When it is normal and leaves pieces of the right shape it is a normal copy: the pieces are again
malnormal.  Where all the boundary is cusp and the rim is essential, its Euler characteristic is
negative.

## Main results

* `Manifold3.Hyperbolisation.IsCopy.exists_openEmbedding`
* `Manifold3.Hyperbolisation.IsCopy.isOrientableManifold`
* `Manifold3.Hyperbolisation.IsCopy.not_boundsDiscIn`
* `Manifold3.Hyperbolisation.noProduct_of_rim_leaves`
* `Manifold3.Hyperbolisation.IsCopy.exists_eulerChar_neg`
* `Manifold3.Hyperbolisation.IsCopy.hasNormalCopy`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Pointwise

namespace Manifold3.Hyperbolisation

/-- A piece beside a surface whose rim leaves the cusp part reaches the outer boundary. -/
theorem noProduct_of_rim_leaves {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A C S H : Set E} (hA : IsCompact A) (hM : TopManifold.IsTopologicalManifold 3 A)
    (hconn : IsConnected A) (hband : IsPolyhedralBand A S H) (hC : IsClosed C)
    (h : ¬ S ∩ setBoundary A ⊆ C) {W : Type} [TopologicalSpace W] (p : W → A)
    (hp : Canon.IsUniversalCover p) (e v : W) (hv : (p v : E) ∉ S)
    (hmeet : (closure (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v) ∩
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) e).Nonempty) :
    (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)ᶜ) v ∩
      p ⁻¹' (TopManifold.boundary 3 A \ Subtype.val ⁻¹' C)).Nonempty := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 hconn
  have : LocallyPathConnectedSpace A := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hc, hc0, -⟩ := hband.exists_collar
  have hSA : S ⊆ A := hband.surface_subset.trans hband.subset
  let T : Canon.TwoSidedCut A := ⟨Subtype.val ⁻¹' S, c, hband.witness.1.2.1.isCompact, hc, hc0⟩
  have hS : TopManifold.IsTopologicalManifold 2 T.surface := hband.witness.2.2.2.1
  have : ConnectedSpace T.surface := by
    obtain ⟨z, hz⟩ := hband.isConnected.nonempty
    refine isConnected_iff_connectedSpace.1 ⟨⟨⟨z, hSA hz⟩, hz⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hSA]
    exact hband.isConnected.isPreconnected
  have : LocallyPathConnectedSpace T.surface := hS.toOther.locallyPathConnectedSpace
  refine T.component_inter_boundary_nonempty hS hp (isPathConnected_iff_pathConnectedSpace.2
    (pathConnectedSpace_iff_connectedSpace.2 inferInstance))
    (hC.preimage continuous_subtype_val) (.inr fun h' => h ?_) hv hmeet
  rintro _ ⟨hz, z, hzb, rfl⟩
  exact h' ⟨hz, hzb⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]

section

variable {Inv : LevelProperty} {d : LevelDatum Inv X} {S₀ : Set X} {S H : Set d.E}

/-- The inverse of the homeomorphism of a copy, into the whole space. -/
theorem IsCopy.exists_openEmbedding (h : IsCopy d S₀ S H)
    (hsub : S₀ ⊆ connectedComponent d.point) :
    ∃ ι : d.carrier → X, IsOpenEmbedding ι ∧ ι '' (Subtype.val ⁻¹' S) = S₀ ∧
      ∀ w, ι w ∈ TopManifold.boundary 3 X ↔ w ∈ TopManifold.boundary 3 d.carrier := by
  obtain ⟨g, hg⟩ := h.exists_homeomorph
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) X
  have hi : IsOpenEmbedding (Subtype.val ∘ g.symm : d.carrier → X) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp g.symm.isOpenEmbedding
  refine ⟨_, hi, ?_, fun w => TopManifold.mem_boundary_iff_of_isOpenEmbedding hi w⟩
  rw [image_comp, ← hg, ← image_comp g.symm g, g.symm_comp_self, image_id,
    Subtype.image_preimage_coe, inter_eq_right.2 hsub]

omit [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- The component of a copy is connected. -/
theorem IsCopy.isConnected_carrier (h : IsCopy d S₀ S H) : IsConnected d.carrier := by
  obtain ⟨g, -⟩ := h.exists_homeomorph
  have : ConnectedSpace (connectedComponent d.point) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  exact isConnected_iff_connectedSpace.2 (g.surjective.connectedSpace g.continuous)

/-- The component of a copy is orientable. -/
theorem IsCopy.isOrientableManifold (h : IsCopy d S₀ S H)
    (hor : Canon.IsOrientableManifold 3 X) (hsub : S₀ ⊆ connectedComponent d.point) :
    Canon.IsOrientableManifold 3 d.carrier := by
  obtain ⟨ι, hι, -⟩ := h.exists_openEmbedding hsub
  have : Nonempty d.carrier := ⟨d.model ⟨d.point, mem_connectedComponent⟩⟩
  exact hor.of_isOpenEmbedding hι

/-- A copy has a rim. -/
theorem IsCopy.rim_nonempty (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hrim : (S₀ ∩ TopManifold.boundary 3 X).Nonempty) :
    ((Subtype.val ⁻¹' S : Set d.carrier) ∩ TopManifold.boundary 3 d.carrier).Nonempty := by
  obtain ⟨ι, -, hιS, hιb⟩ := h.exists_openEmbedding hsub
  obtain ⟨z, hz, hzb⟩ := hrim
  obtain ⟨w, hw, rfl⟩ := hιS.ge hz
  exact ⟨w, hw, (hιb w).1 hzb⟩

/-- The rim of a copy of a surface with essential rim is essential. -/
theorem IsCopy.not_boundsDiscIn (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hdisc : ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 X)
      (S₀ ∩ TopManifold.boundary 3 X)) :
    ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 d.carrier)
      ((Subtype.val ⁻¹' S : Set d.carrier) ∩ TopManifold.boundary 3 d.carrier) := by
  obtain ⟨ι, hι, hιS, hιb⟩ := h.exists_openEmbedding hsub
  rintro ⟨f, hf, hfb, hfr⟩
  refine hdisc ⟨ι ∘ f, hι.isEmbedding.comp hf,
    range_subset_iff.2 fun z => (hιb _).2 (hfb ⟨z, rfl⟩), ?_⟩
  rw [image_comp, hfr, ← hιS]
  exact Subset.antisymm (image_subset_iff.2 fun w hw => ⟨mem_image_of_mem ι hw.1, (hιb w).2 hw.2⟩)
    (by rintro _ ⟨⟨w, hw, rfl⟩, hwb⟩; exact ⟨w, ⟨hw, (hιb w).1 hwb⟩, rfl⟩)

end

section

variable {d : LevelDatum towerInvariant X} {S₀ : Set X} {S H : Set d.E}

/-- Where the rim is in the cusp part the Euler characteristic is negative. -/
theorem IsCopy.exists_eulerChar_neg (h : IsCopy d S₀ S H) (hor : Canon.IsOrientableManifold 3 X)
    (hsub : S₀ ⊆ connectedComponent d.point) (hrim : (S₀ ∩ TopManifold.boundary 3 X).Nonempty)
    (hdisc : ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 X)
      (S₀ ∩ TopManifold.boundary 3 X))
    (honce : ∀ (W : Type) [TopologicalSpace W] (p : W → d.carrier), Canon.IsUniversalCover p →
      ∀ u v : W, IsPreconnected (connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' S)) u ∩
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' d.cusp)) v))
    (hcusp : S ∩ setBoundary d.carrier ⊆ d.cusp) : ∃ χ < 0, Canon.HasEulerChar S₀ χ := by
  obtain ⟨x, hx, hxb⟩ := h.rim_nonempty hsub hrim
  obtain ⟨ι, hι, hιS, -⟩ := h.exists_openEmbedding hsub
  have hA : IsCompact d.carrier :=
    Canon.GluingSpines.isCompact_of_isCompactPolyhedron d.level.isCompactPolyhedron
  have : CompactSpace d.carrier := isCompact_iff_compactSpace.1 hA
  have : ConnectedSpace d.carrier := isConnected_iff_connectedSpace.1 h.isConnected_carrier
  have : LocallyPathConnectedSpace d.carrier := d.level.isManifold.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace d.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, p, hp, hsurj, hsc, -⟩ := Canon.exists_simplyConnected_covering
    (IsSplitting.exists_nhds_loops_null d.level.isManifold)
  have hcyc := not_isCyclic_of_rim_subset (x := ⟨x, hx⟩) d.level (h.isOrientableManifold hor hsub)
    h.band hxb d.property.1.injective d.property.2 ⟨hp, hsurj, hsc⟩
    (honce W p ⟨hp, hsurj, hsc⟩) (h.not_boundsDiscIn hsub hdisc) hcusp
  obtain ⟨c, hc, -, -⟩ := h.band.exists_collar
  set S₁ : Set d.carrier := Subtype.val ⁻¹' S
  have : CompactSpace S₁ :=
    isCompact_iff_compactSpace.1 h.band.witness.2.2.2.2.2.1.isCompact
  have : ConnectedSpace S₁ := by
    refine isConnected_iff_connectedSpace.1 ⟨⟨x, hx⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (h.band.surface_subset.trans h.band.subset)]
    exact h.band.isConnected.isPreconnected
  have hSm : TopManifold.IsTopologicalManifold 2 S₁ := h.band.witness.2.2.2.1
  obtain ⟨g, b, hty, -, hfree⟩ := (Canon.isOrientableManifold_two_of_prod_real hSm.toOther
    ((h.isOrientableManifold hor hsub).of_isOpenEmbedding hc)).exists_isSurfaceOfType ⟨x, hx⟩
  have hb : 0 < b := by
    obtain ⟨e⟩ := hty.boundaryComponents
    refine Fin.pos (e (ConnectedComponents.mk ⟨⟨x, hx⟩, ?_⟩))
    rw [← TopManifold.boundary_eq_other_of_other hSm.toOther]
    exact (h.band.witness.1.mem_boundary_subtype_iff _).2 hxb
  let e : S₁ ≃ₜ S₀ := (hι.isEmbedding.homeomorphImage S₁).trans (Homeomorph.setCongr hιS)
  refine ⟨_, ?_, (hty.hasEulerChar hb).of_homotopyEquiv e.toHomotopyEquiv⟩
  by_contra! hχ
  simp only [Canon.surfaceEulerChar] at hχ
  refine hcyc ?_
  obtain ⟨e'⟩ := hfree hb
  have : Subsingleton (Fin (2 * g + b - 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
  refine e'.isCyclic.2 ?_
  rcases isEmpty_or_nonempty (Fin (2 * g + b - 1)) with h' | ⟨⟨k⟩⟩
  · infer_instance
  · refine isCyclic_iff_exists_zpowers_eq_top.2 ⟨.of k, ?_⟩
    rw [Subgroup.zpowers_eq_closure, ← FreeGroup.closure_range_of]
    congr 1
    exact Set.ext fun z => ⟨fun hz => hz ▸ ⟨k, rfl⟩,
      fun ⟨i, hi⟩ => hi ▸ congrArg FreeGroup.of (Subsingleton.elim i k)⟩

/-- **A normal copy**, once the pieces that it leaves have the shape of a level. -/
theorem IsCopy.hasNormalCopy (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hrim : (S₀ ∩ TopManifold.boundary 3 X).Nonempty)
    (hn : IsNormalCut d.carrier d.cusp d.sides S)
    (hshape : ∀ A' : Set (d.E × ℝ), IsBandCut d.carrier S A' → ∀ x : A',
      IsTowerShape (connectedComponentIn A' x)
        (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' d.cusp))
        (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' newSides d.cusp d.sides S))) :
    HasNormalCopy d S₀ := by
  obtain ⟨x, hx, hxb⟩ := h.rim_nonempty hsub hrim
  exact ⟨S, H, h.band, h.transverse, hn, h.exists_homeomorph, fun A' hA' a =>
    ⟨hshape A' hA' a, d.property.2.of_isBandCut d.level h.isConnected_carrier h.band
      ⟨x, hx, x, hxb, rfl⟩ hn hA' a⟩⟩

end

end Manifold3.Hyperbolisation

end
