import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CollarGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides

/-!
# A closed manifold as its two sides glued back

A side with a collar of its frontier and the outside with the collar turned round, each widened
by the whole collar, are two collared pieces whose gluing by the identity of the surface is the
manifold.

## Main definitions

* `IsSideCollar.lowPiece`, `IsSideCollar.highPiece`: the two widened sides, with their collars
  `lowEnd` and `highEnd`.

## Main results

* `IsSideCollar.isCollar_lowEnd`, `IsSideCollar.isCollar_highEnd`;
* `IsSideCollar.isGlueData`: the manifold is glued from the pieces by the identity.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {M : ClosedOrientedManifold 3} {C : F × ℝ → M.carrier}
  {U : Set M.carrier}

namespace IsSideCollar

/-- The range of a collar is open. -/
theorem isOpenEmbedding (h : IsSideCollar C U) : IsOpenEmbedding C :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective h.isLocalDiffeomorph.isLocalHomeomorph h.injective

/-- The side with the collar. -/
def lowPiece (h : IsSideCollar C U) : TopologicalSpace.Opens M.carrier :=
  ⟨U ∪ range C, h.isOpen.union h.isOpenEmbedding.isOpen_range⟩

/-- The outside with the collar. -/
def highPiece (h : IsSideCollar C U) : TopologicalSpace.Opens M.carrier :=
  ⟨(closure U)ᶜ ∪ range C, isClosed_closure.isOpen_compl.union h.isOpenEmbedding.isOpen_range⟩

/-- The collar in the side. -/
def lowEnd (h : IsSideCollar C U) (z : F × ℝ) : h.lowPiece :=
  ⟨C z, .inr (mem_range_self z)⟩

/-- The collar turned round, in the outside. -/
def highEnd (h : IsSideCollar C U) (z : F × ℝ) : h.highPiece :=
  ⟨C (z.1, -z.2), .inr (mem_range_self _)⟩

/-- The outside holds exactly the positive levels. -/
theorem notMem_closure_iff (h : IsSideCollar C U) (p : F) (t : ℝ) :
    C (p, t) ∉ closure U ↔ 0 < t := by
  rw [closure_eq_self_union_frontier, mem_union, not_or, h.mem_iff, h.frontier_eq,
    h.injective.mem_set_image]
  simp only [mem_prod, mem_univ, true_and, mem_singleton_iff, not_lt]
  exact ⟨fun ⟨h0, hne⟩ => h0.lt_of_ne' hne, fun ht => ⟨ht.le, ht.ne'⟩⟩

/-- An end of the collar towards a closed set of levels meets an open set missing them only near
the finite levels. -/
theorem notMem_closure_image [CompactSpace F] (h : IsSideCollar C U) {V : Set M.carrier}
    (hV : IsOpen V)
    {S : Set ℝ} (hS : IsClosed S) {K : Set ℝ} (hK : IsCompact K)
    (hVS : ∀ p t, C (p, t) ∈ V → t ∈ S → t ∈ K) {x : M.carrier} (hx : x ∈ V)
    (hr : x ∉ range C) : x ∉ closure (C '' (univ ×ˢ S)) := fun hcl => by
  have hc : IsClosed (C '' (univ ×ˢ (K ∩ S))) := ((isCompact_univ.prod (hK.inter_right hS)).image
    h.isLocalDiffeomorph.contMDiff.continuous).isClosed
  obtain ⟨y, ⟨hyV, hyK⟩, ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩⟩ := mem_closure_iff.1 hcl _
    (hV.inter hc.isOpen_compl) ⟨hx, fun h' => hr (image_subset_range _ _ h')⟩
  exact hyK ⟨(p, t), ⟨mem_univ _, hVS p t hyV ht, ht⟩, rfl⟩

/-- The collar of the side is a collar. -/
theorem isCollar_lowEnd [CompactSpace F] (h : IsSideCollar C U) : IsCollar h.lowEnd := by
  refine ⟨fun z => (h.lowPiece.isLocalDiffeomorph_val _).of_comp
    ((h.isLocalDiffeomorph.contMDiff.continuous.subtype_mk _).continuousAt)
    (h.isLocalDiffeomorph z), fun _ _ e => h.injective (congrArg Subtype.val e), fun a => ?_⟩
  refine isClosed_of_closure_subset fun x hx => ?_
  have hx' : x.1 ∈ closure (C '' (univ ×ˢ Ici a)) := by
    refine map_mem_closure continuous_subtype_val hx ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  by_cases hr : x.1 ∈ range C
  · obtain ⟨z, hz⟩ := hr
    refine ⟨z, ?_, Subtype.ext hz⟩
    have : z ∈ C ⁻¹' closure (C '' (univ ×ˢ Ici a)) := show C z ∈ _ from hz.symm ▸ hx'
    rw [h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      h.isOpenEmbedding.continuous, h.injective.preimage_image,
      (isClosed_univ.prod isClosed_Ici).closure_eq] at this
    exact this
  · exact absurd hx' (h.notMem_closure_image h.isOpen isClosed_Ici isCompact_Icc
      (fun p t ht hta => (⟨hta, ((h.mem_iff p t).1 ht).le⟩ : t ∈ Icc a 0))
        (x.2.resolve_right hr) hr)

/-- The collar of the outside is a collar. -/
theorem isCollar_highEnd [CompactSpace F] (h : IsSideCollar C U) : IsCollar h.highEnd := by
  let P : (F × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (F × ℝ) :=
    (Diffeomorph.refl (𝓡 2) F ∞).prodCongr (ContinuousLinearEquiv.neg ℝ).toDiffeomorph
  refine ⟨fun z => (h.highPiece.isLocalDiffeomorph_val _).of_comp
    (((h.isLocalDiffeomorph.contMDiff.continuous.comp P.continuous).subtype_mk _).continuousAt)
    ((P.isLocalDiffeomorph z).comp _ _ (h.isLocalDiffeomorph _)),
    fun _ _ e => P.injective (h.injective (congrArg Subtype.val e)), fun a => ?_⟩
  refine isClosed_of_closure_subset fun x hx => ?_
  have hx' : x.1 ∈ closure (C '' (univ ×ˢ Iic (-a))) := by
    refine map_mem_closure continuous_subtype_val hx ?_
    rintro _ ⟨⟨p, t⟩, ⟨-, ht : a ≤ t⟩, rfl⟩
    exact ⟨(p, -t), ⟨mem_univ _, neg_le_neg ht⟩, rfl⟩
  by_cases hr : x.1 ∈ range C
  · obtain ⟨⟨p, t⟩, hz⟩ := hr
    refine ⟨(p, -t), ?_, Subtype.ext (by simpa [highEnd] using hz)⟩
    have : (p, t) ∈ C ⁻¹' closure (C '' (univ ×ˢ Iic (-a))) :=
      show C (p, t) ∈ _ from hz.symm ▸ hx'
    rw [h.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      h.isOpenEmbedding.continuous, h.injective.preimage_image,
      (isClosed_univ.prod isClosed_Iic).closure_eq] at this
    have ht : t ≤ -a := this.2
    exact ⟨mem_univ _, show a ≤ -t by linarith⟩
  · exact absurd hx' (h.notMem_closure_image isClosed_closure.isOpen_compl isClosed_Iic
      isCompact_Icc (fun p t ht hta =>
        (⟨((h.notMem_closure_iff p t).1 ht).le, hta⟩ : t ∈ Icc 0 (-a)))
      (x.2.resolve_right hr) hr)

/-- The manifold is glued from the two pieces by the identity. -/
theorem isGlueData (h : IsSideCollar C U) :
    IsGlueData (M.orientation.restrict h.lowPiece) (M.orientation.restrict h.highPiece)
      h.lowEnd h.highEnd id (Subtype.val : h.lowPiece → M.carrier)
      (Subtype.val : h.highPiece → M.carrier) where
  isLocalDiffeomorph_left := h.lowPiece.isLocalDiffeomorph_val
  isLocalDiffeomorph_right := h.highPiece.isLocalDiffeomorph_val
  injective_left := Subtype.val_injective
  injective_right := Subtype.val_injective
  preservesOrientation_left := M.orientation.isOrientationPreserving_restrict _
  preservesOrientation_right := M.orientation.isOrientationPreserving_restrict _
  cover := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ closure U
    · rw [closure_eq_self_union_frontier, h.frontier_eq] at hx
      exact .inl ⟨⟨x, hx.imp id fun hx => image_subset_range _ _ hx⟩, rfl⟩
    · exact .inr ⟨⟨x, .inl hx⟩, rfl⟩
  eq_iff a b := by
    constructor
    · intro e
      obtain ⟨⟨p, t⟩, hz⟩ : a.1 ∈ range C := by
        rcases a.2 with ha | ha
        · exact e ▸ b.2.resolve_left fun hb => hb (subset_closure (e ▸ ha))
        · exact ha
      exact ⟨p, -t, Subtype.ext (by simp [highEnd, hz, e]), Subtype.ext (by simp [lowEnd, hz])⟩
    · rintro ⟨p, t, rfl, rfl⟩
      rfl

end IsSideCollar

end Canon
