import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.Basic
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Shrink

/-!
# Existence of surgery inside a bordism

A framed link in the interior of a bordism of surfaces has a result of surgery which is again a
bordism of the same surfaces: the collars, shrunk off the link, are carried over by the gluing map.

## Main definitions

* `Canon.Bordism.pushCollars`

## Main results

* `Canon.Bordism.isSurgeryAlong_pushCollars`
* `Canon.Bordism.exists_isSurgeryAlong`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y : ClosedOrientedManifold 2} (W : Bordism X Y)

/-- A collar, shrunk, misses a closed set off its zero section. -/
theorem Bordism.exists_shrink_mapsTo {Z : ClosedOrientedManifold 2} {c : Z.Collar → W.carrier}
    (hc : Continuous c) {A : Set W.carrier} (hA : IsClosed A) (h0 : ∀ z, c (z, 0) ∉ A) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ p, c (Prod.map id (Manifold.shrinkCoord δ) p) ∉ A := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Z.carrier))
    (isCompact_singleton (x := (0 : EuclideanHalfSpace 1))) (hA.isOpen_compl.preimage hc) (by
      rintro ⟨z, s⟩ ⟨-, rfl : s = 0⟩
      exact h0 z)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ s : EuclideanHalfSpace 1,
      Manifold.halfLineCoord s < δ → s ∈ v := by
    have hpre : Manifold.halfLineMk ⁻¹' v ∈ 𝓝[≥] (0 : ℝ) := by
      refine (Manifold.continuous_halfLineMk.continuousWithinAt).preimage_mem_nhdsWithin
        (hv.mem_nhds ?_)
      rw [show Manifold.halfLineMk 0 = 0 by
        rw [← Manifold.halfLineCoord_zero, Manifold.halfLineMk_coord]]
      exact hv0 rfl
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hpre
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have := hsub ⟨Manifold.halfLineCoord_nonneg s, hs⟩
    rwa [mem_preimage, Manifold.halfLineMk_coord] at this
  exact ⟨δ, hδ, fun δ' hδ' p => @huv (p.1, _)
    ⟨hu trivial, hball _ ((Manifold.halfLineCoord_shrinkCoord_lt hδ'.1 p.2).trans_le hδ'.2)⟩⟩

section Push

variable {Z : ClosedOrientedManifold 2} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (collarModel 2) ∞ M]
  {δ : ℝ} {c : Z.Collar → W.carrier} {ψ : W.carrier → M} {V : Set W.carrier}

omit [IsManifold (collarModel 2) ∞ M] in
/-- A shrunk collar followed by a map that is a local diffeomorphism on it is one. -/
private theorem isLocalDiffeomorph_pushed (hδ : 0 < δ)
    (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c)
    (hψ : ∀ p ∈ V, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ p)
    (hcV : ∀ p, c (Prod.map id (Manifold.shrinkCoord δ) p) ∈ V) :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (ψ ∘ c ∘ Prod.map id (Manifold.shrinkCoord δ)) := fun p =>
  (((Diffeomorph.refl (𝓡 2) Z.carrier ∞).isLocalDiffeomorph.prodMap
    (Manifold.isLocalDiffeomorph_shrinkCoord hδ)) p).comp _ _
      ((hc _).comp _ _ (hψ _ (hcV p)))

/-- A shrunk collar followed by a map that keeps orientation on it is as oriented as before. -/
private theorem preservesOrientationAt_pushed (hδ : 0 < δ)
    {o : ManifoldOrientation (collarModel 2) W.carrier}
    {o' : ManifoldOrientation (collarModel 2) M}
    (hc : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ c)
    (ho : IsOrientationPreserving Z.collarOrientation o c)
    (hψ : ∀ p ∈ V, IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ p)
    (hψo : ∀ p ∈ V, PreservesOrientationAt o o' ψ p)
    (hcV : ∀ p, c (Prod.map id (Manifold.shrinkCoord δ) p) ∈ V) :
    IsOrientationPreserving Z.collarOrientation o'
      (ψ ∘ c ∘ Prod.map id (Manifold.shrinkCoord δ)) := fun p => by
  have hs : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞
      (Prod.map id (Manifold.shrinkCoord δ) : Z.Collar → Z.Collar) :=
    (Diffeomorph.refl (𝓡 2) Z.carrier ∞).isLocalDiffeomorph.prodMap
      (Manifold.isLocalDiffeomorph_shrinkCoord hδ)
  have hso : IsOrientationPreserving Z.collarOrientation Z.collarOrientation
      (Prod.map id (Manifold.shrinkCoord δ) : Z.Collar → Z.Collar) :=
    (isOrientationPreserving_id _).prodMap (Manifold.isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((Manifold.isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp))
  exact PreservesOrientationAt.comp (g := ψ) (f := c ∘ Prod.map id (Manifold.shrinkCoord δ))
    (hψo _ (hcV p))
    ((ho.comp hso (hc.mdifferentiable (by simp)) (hs.mdifferentiable (by simp))) p)
    ((hψ _ (hcV p)).mdifferentiableAt (by simp))
    (((hs p).comp _ _ (hc _)).mdifferentiableAt (by simp))

end Push

namespace Bordism

variable {W} {ι : Type*} {τ : ι → Circle × ℂ → W.carrier} {N : Type} [TopologicalSpace N]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) N]
  [IsManifold (collarModel 2) ∞ N] [T2Space N] [CompactSpace N]
  {o' : ManifoldOrientation (collarModel 2) N} {σ : ι → Circle × ℂ → N} {ψ : W.carrier → N}
  (hg : IsFramedSurgeryGluing W.orientation o' τ σ ψ)
  (hψ : ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ,
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ p)
  (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) {δ : ℝ} (hδ : 0 < δ)
  (hin : ∀ p, W.inCollar (Prod.map id (Manifold.shrinkCoord δ) p) ∉ ⋃ i, coreCircle (τ i))
  (hout : ∀ p, W.outCollar (Prod.map id (Manifold.shrinkCoord δ) p) ∉ ⋃ i, coreCircle (τ i))

/-- The bordism on the new manifold of a surgery with the collars of the old one, shrunk off the
link and carried over by the gluing map. -/
@[reducible]
def pushCollars : Bordism X Y where
  carrier := N
  orientation := o'
  inCollar := ψ ∘ W.inCollar ∘ Prod.map id (Manifold.shrinkCoord δ)
  outCollar := ψ ∘ W.outCollar ∘ Prod.map id (Manifold.shrinkCoord δ)
  isOpenEmbedding_inCollar :=
    (isLocalDiffeomorph_pushed W hδ W.isLocalDiffeomorph_inCollar hψ hin).isOpenEmbedding
      fun p q e => (W.isOpenEmbedding_inCollar.injective.comp
        (injective_id.prodMap (Manifold.shrinkCoord_injective hδ)))
          (hg.injOn (hin p) (hin q) e)
  isOpenEmbedding_outCollar :=
    (isLocalDiffeomorph_pushed W hδ W.isLocalDiffeomorph_outCollar hψ hout).isOpenEmbedding
      fun p q e => (W.isOpenEmbedding_outCollar.injective.comp
        (injective_id.prodMap (Manifold.shrinkCoord_injective hδ)))
          (hg.injOn (hout p) (hout q) e)
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_pushed W hδ W.isLocalDiffeomorph_inCollar hψ hin
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_pushed W hδ W.isLocalDiffeomorph_outCollar hψ hout
  isOrientationPreserving_inCollar :=
    preservesOrientationAt_pushed W hδ W.isLocalDiffeomorph_inCollar
      W.isOrientationPreserving_inCollar hψ
      (fun p hp => hg.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)) hin
  isOrientationReversing_outCollar :=
    preservesOrientationAt_pushed W hδ (o := -W.orientation) W.isLocalDiffeomorph_outCollar
      W.isOrientationReversing_outCollar hψ (fun p hp => preservesOrientationAt_neg_neg_iff.2
        (hg.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))) hout
  disjoint_collars := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    disjoint_left.1 W.disjoint_collars ⟨_, rfl⟩
      ⟨_, hg.injOn (hout q) (hin p) (hq.trans hp.symm)⟩
  boundary_eq := by
    rw [image_comp ψ, image_comp ψ, Manifold.image_zero_comp_shrink W.inCollar hδ,
      Manifold.image_zero_comp_shrink W.outCollar hδ, ← image_union, ← W.boundary_eq]
    refine Subset.antisymm (fun w hw => ?_) ?_
    · have hw' : w ∉ ⋃ i, coreCircle (σ i) := fun hm => by
        obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
        exact ((((𝓡 1).prod 𝓘(ℝ, ℂ))).isInteriorPoint_iff_not_isBoundaryPoint (z, 0)).1
          BoundarylessManifold.isInteriorPoint
          (((hg.newTube_isLocalDiffeomorph i (z, 0)).isBoundaryPoint_iff (by simp)).2 hw)
      obtain ⟨p, hp, rfl⟩ := hg.image_compl.ge hw'
      exact ⟨p, ((hψ p hp).isBoundaryPoint_iff (by simp)).2 hw, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ((hψ p fun hm => ?_).isBoundaryPoint_iff (by simp)).1 hp
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
      exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hint i (mem_range_self (z, 0))) hp

/-- The bordism with the pushed collars is surgery on the link inside the old one. -/
theorem isSurgeryAlong_pushCollars :
    W.IsSurgeryAlong (pushCollars hg hψ hint hδ hin hout) τ σ ψ := by
  have heq : ∀ {Z : ClosedOrientedManifold 2} (c : Z.Collar → W.carrier) (z : Z.carrier),
      ψ ∘ c =ᶠ[𝓝 (z, 0)] ψ ∘ c ∘ Prod.map id (Manifold.shrinkCoord δ) :=
    fun c z => (Bordism.eventually_halfLineCoord_lt z (show 0 < δ / 8 by linarith)).mono
      fun p hp => congrArg (fun s => ψ (c (p.1, s))) (Manifold.shrinkCoord_of_le hδ hp.le).symm
  refine ⟨hg, hint, fun i => ?_, heq W.inCollar, heq W.outCollar⟩
  rintro _ ⟨q, rfl⟩
  refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hq => ?_
  exact ((((𝓡 1).prod 𝓘(ℝ, ℂ))).isInteriorPoint_iff_not_isBoundaryPoint q).1
    BoundarylessManifold.isInteriorPoint
    (((hg.newTube_isLocalDiffeomorph i q).isBoundaryPoint_iff (by simp)).2 hq)

variable (W) in
/-- Both collars of a bordism, shrunk by any small enough amount, miss a link in its interior. -/
theorem exists_shrink_avoiding (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      (∀ p, W.inCollar (Prod.map id (Manifold.shrinkCoord δ) p) ∉ ⋃ i, coreCircle (τ i)) ∧
      ∀ p, W.outCollar (Prod.map id (Manifold.shrinkCoord δ) p) ∉ ⋃ i, coreCircle (τ i) := by
  have := h.finite
  have hCc : IsClosed (⋃ i, coreCircle (τ i)) := (isCompact_iUnion fun i => isCompact_range
    ((h.tube i).isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hb : ∀ p, (collarModel 2).IsBoundaryPoint p → p ∉ ⋃ i, coreCircle (τ i) := fun p hp hm => by
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
    exact ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hint i (mem_range_self (z, 0))) hp
  obtain ⟨d, hd, hin'⟩ := W.exists_shrink_mapsTo W.isOpenEmbedding_inCollar.continuous hCc
    fun z => hb _ (W.boundary_eq.ge (Or.inl ⟨(z, 0), rfl, rfl⟩))
  obtain ⟨d', hd', hout'⟩ := W.exists_shrink_mapsTo W.isOpenEmbedding_outCollar.continuous hCc
    fun z => hb _ (W.boundary_eq.ge (Or.inr ⟨(z, 0), rfl, rfl⟩))
  exact ⟨min d d', lt_min hd hd', fun δ hδd =>
    ⟨hin' δ ⟨hδd.1, hδd.2.trans (min_le_left _ _)⟩,
      hout' δ ⟨hδd.1, hδd.2.trans (min_le_right _ _)⟩⟩⟩

end Bordism

/-- Every framed link in the interior of a bordism of surfaces has a result of surgery, a bordism
of the same surfaces whose collars are the images of the given ones, shrunk by any small enough
amount. -/
theorem Bordism.exists_isSurgeryAlong {ι : Type*} {τ : ι → Circle × ℂ → W.carrier}
    (h : IsFramedLinkTubes W.orientation τ)
    (hint : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      ∃ (W' : Bordism X Y) (σ : ι → Circle × ℂ → W'.carrier) (ψ : W.carrier → W'.carrier),
        W.IsSurgeryAlong W' τ σ ψ ∧
        W'.inCollar = ψ ∘ W.inCollar ∘ Prod.map id (Manifold.shrinkCoord δ) ∧
        W'.outCollar = ψ ∘ W.outCollar ∘ Prod.map id (Manifold.shrinkCoord δ) := by
  obtain ⟨N, _, _, _, _, _, o', σ, ψ, hg, hloc⟩ := h.exists_gluing
  obtain ⟨δ₀, hδ₀, hav⟩ := W.exists_shrink_avoiding h hint
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have hψ : ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ p :=
    fun p hp => hloc p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
  exact ⟨pushCollars hg hψ hint hδ.1 (hav δ hδ).1 (hav δ hδ).2, σ, ψ,
    isSurgeryAlong_pushCollars hg hψ hint hδ.1 (hav δ hδ).1 (hav δ hδ).2, rfl, rfl⟩

end Canon

end
