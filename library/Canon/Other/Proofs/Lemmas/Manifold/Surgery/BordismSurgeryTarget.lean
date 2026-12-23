import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm

/-!
# Surgery inside a bordism, read in a diffeomorphic one

An orientation-preserving diffeomorphism of the surgered bordism that keeps the collars near the
boundary carries surgery inside a bordism to surgery inside it.

## Main definitions

* `Canon.Bordism.mapDiffeomorph`

## Main results

* `Canon.Bordism.IsSurgeryAlong.map_target`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 2}

/-- A bordism moved by an orientation-preserving diffeomorphism of its manifold. -/
@[reducible]
def mapDiffeomorph (W : Bordism X Y) {N : Type} [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
    [IsManifold (collarModel 2) ∞ N] [T2Space N] [CompactSpace N]
    {o : ManifoldOrientation (collarModel 2) N}
    (Φ : W.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N)
    (hΦ : IsOrientationPreserving W.orientation o Φ) : Bordism X Y where
  carrier := N
  orientation := o
  inCollar := Φ ∘ W.inCollar
  outCollar := Φ ∘ W.outCollar
  isOpenEmbedding_inCollar := Φ.toHomeomorph.isOpenEmbedding.comp W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := Φ.toHomeomorph.isOpenEmbedding.comp W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar p :=
    (W.isLocalDiffeomorph_inCollar p).comp _ _ (Φ.isLocalDiffeomorph _)
  isLocalDiffeomorph_outCollar p :=
    (W.isLocalDiffeomorph_outCollar p).comp _ _ (Φ.isLocalDiffeomorph _)
  isOrientationPreserving_inCollar :=
    hΦ.comp W.isOrientationPreserving_inCollar (Φ.mdifferentiable (by simp))
      (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
  isOrientationReversing_outCollar p :=
    PreservesOrientationAt.comp (g := Φ) (f := W.outCollar)
      (preservesOrientationAt_neg_neg_iff.2 (hΦ _)) (W.isOrientationReversing_outCollar p)
      (Φ.mdifferentiable (by simp) _) (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) p)
  disjoint_collars := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff Φ.injective).2 W.disjoint_collars
  boundary_eq := by
    rw [image_comp, image_comp, ← image_union, ← W.boundary_eq]
    ext q
    obtain ⟨p, rfl⟩ := Φ.surjective q
    refine ⟨fun h => ⟨p, ((Φ.isLocalDiffeomorph p).isBoundaryPoint_iff (by simp)).2 h, rfl⟩, ?_⟩
    rintro ⟨p', hp', e⟩
    obtain rfl : p' = p := Φ.injective e
    exact ((Φ.isLocalDiffeomorph p').isBoundaryPoint_iff (by simp)).1 hp' 

end Canon.Bordism

namespace Canon.Bordism.IsSurgeryAlong

variable {X Y : ClosedOrientedManifold 2} {W W' W'' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier} {ψ : W.carrier → W'.carrier}

/-- Surgery followed by a diffeomorphism that preserves orientation and keeps the collars near the
boundary is surgery. -/
theorem map_target (h : W.IsSurgeryAlong W' τ σ ψ)
    (Φ : W'.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W''.carrier)
    (hΦ : IsOrientationPreserving W'.orientation W''.orientation Φ)
    (hin : ∀ x, Φ ∘ W'.inCollar =ᶠ[𝓝 (x, 0)] W''.inCollar)
    (hout : ∀ y, Φ ∘ W'.outCollar =ᶠ[𝓝 (y, 0)] W''.outCollar) :
    W.IsSurgeryAlong W'' τ (fun i => Φ ∘ σ i) (Φ ∘ ψ) := by
  have hg := h.gluing
  have hσ : ∀ i, coreCircle (Φ ∘ σ i) = Φ '' coreCircle (σ i) := fun i => by
    simp only [coreCircle, ← range_comp]
    rfl
  refine ⟨⟨hg.link, fun i => Φ.toHomeomorph.isOpenEmbedding.comp (hg.newTube_isOpenEmbedding i),
    fun i q => (hg.newTube_isLocalDiffeomorph i q).comp _ _ (Φ.isLocalDiffeomorph _),
    fun i j hij => ?_, Φ.contMDiff.comp_contMDiffOn hg.contMDiffOn, Φ.injective.comp_injOn hg.injOn,
    ?_, fun p hp => ?_, fun i z w hw => congrArg Φ (hg.gluing i z w hw), fun p hp hb => ?_⟩,
    h.range_subset, fun i => ?_, fun x => ?_, fun y => ?_⟩
  · show Disjoint _ _
    rw [hσ, hσ]
    exact (disjoint_image_iff Φ.injective).2 (hg.newTube_disjoint hij)
  · rw [image_comp, hg.image_compl, image_compl_eq (f := ⇑Φ) Φ.bijective, image_iUnion]
    simp only [hσ]
  · have hd := h.isLocalDiffeomorphAt (show p ∈ (⋃ i, coreCircle (τ i))ᶜ from fun hm =>
      (mem_iUnion.1 hm).elim hp)
    have hψ : PreservesOrientationAt W.orientation W'.orientation ψ p := hg.orientation p hp
    have hΦ' : PreservesOrientationAt W'.orientation W''.orientation Φ (ψ p) := hΦ _
    have hc : PreservesOrientationAt W.orientation W''.orientation (Φ ∘ ψ) p :=
      hΦ'.comp hψ (Φ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))
    exact hc
  · show 𝓝 (Φ (ψ p)) ≤ _
    rw [← Filter.map_map]
    exact (Φ.toHomeomorph.map_nhds_eq (ψ p)).ge.trans (Filter.map_mono (hg.nhds_le_map p hp hb))
  · rintro _ ⟨q, rfl⟩
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.range_newTube_subset i (mem_range_self q))
        (((Φ.isLocalDiffeomorph (σ i q)).isBoundaryPoint_iff (by simp)).2 hb)
  · filter_upwards [h.comp_inCollar x, hin x] with q h1 h2
    exact (congrArg Φ h1).trans h2
  · filter_upwards [h.comp_outCollar y, hout y] with q h1 h2
    exact (congrArg Φ h1).trans h2

end Canon.Bordism.IsSurgeryAlong

end
