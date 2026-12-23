/-
The order of the seams is determined by their classes.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamOrder
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SmallDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.Order
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.SmoothIso

/-!
# The classes of the seams

A surface is glued from strips and discs in two ways, along the same classes of arcs. If the discs
have at least three seams, the seams of the same classes follow each other in the same order along
the discs.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.mk_arc_seams_notMem_constantArcs`
* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.next_eq_of_mk_eq`
-/

open Set Function Topology TopologicalSpace Manifold ChainFactorization OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A strip is oriented if its image is. -/
theorem Strip.preserves_of_map {S P : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) 1 P] {g : S → P}
    (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Injective g)
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) P}
    (hgo : o.Preserves o' g) (l : Strip S)
    (h : (planeOrientation.restrictOpens halfAnnulus).Preserves o' (l.map hg hgi).toFun) :
    (planeOrientation.restrictOpens halfAnnulus).Preserves o l.toFun := fun x =>
  .of_comp_left (hgo _) (h x) ((hg _).mdifferentiableAt (by simp))
    ((l.isLocalDiffeomorph x).mdifferentiableAt (by simp))

namespace SurfaceFamily

variable {L : Type u} {α β γ γ' : OpenClosedBoundary L} {n : ℕ}

/-- The open boundaries of a component are its ends. -/
theorem exists_isEnds_component {X : SurfaceFamily α β n} {b : ExtendedSimplex n}
    {o : Manifold.Orientation (𝓡∂ 2) X.carrier} (ho : IsComplexOrientation o (X.J b))
    {x : X.carrier} {V : Opens X.carrier} (hV : (V : Set X.carrier) = connectedComponent x) :
    ∃ e : X.endsAt x → EuclideanHalfSpace 2 → V, IsEnds 2 (o.restrictOpens V) e := by
  have h1 : ‖(edgePoint (3 / 2)).1‖ = 3 / 2 := (norm_edgePoint _).trans (by norm_num)
  obtain ⟨e, he, -⟩ := (isEnds ho).exists_restrict (V := V) (P := (· ∈ X.endsAt x))
    (hV ▸ isClosed_connectedComponent) (w := edgePoint (3 / 2)) (by rw [h1]; norm_num)
    (by rw [h1]; norm_num) fun k => by
      obtain ⟨z, hz⟩ : ∃ z, (X.collarStrip b k).toFun z = X.ends b k (edgePoint (3 / 2)) := by
        rcases k with k | k <;> exact ⟨_, rfl⟩
      rw [mem_endsAt_iff b z, hz, ← hV]
      rfl
  exact ⟨e, he⟩

namespace AreStripsDiscs

variable {B : SurfaceFamily α γ 0} {D : SurfaceFamily γ β 0}
  {Z : SurfaceFamily α β 0} {i j} (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j)
  (hβ : β.numOpen = 0) (b : ExtendedSimplex 0)

include hBD hβ

/-- The component of a seam of a disc with at least three seams. -/
theorem exists_component {o : Manifold.Orientation (𝓡∂ 2) Z.carrier}
    (ho : IsComplexOrientation o (Z.J b)) {s : Fin γ.numOpen}
    (hs : D.next (D.next (.inl s)) ≠ .inl s) :
    ∃ V : Opens Z.carrier, (V : Set Z.carrier) =
      connectedComponent ((h.seams b s).toFun (middlePoint 0)) ∧ ConnectedSpace V ∧
      ((𝓡∂ 2).boundary V).Nonempty ∧ ∃ (ι : Type) (_ : Finite ι) (e : ι → EuclideanHalfSpace 2 → V),
      IsEnds 2 (o.restrictOpens V) e ∧ ¬ (SimplyConnectedSpace V ∧ Nat.card ι ≤ 2 ∨
        Nonempty (V ≃ₜ Circle × I)) := by
  have : LocallyConnectedSpace Z.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Z.carrier
  let x := (h.seams b s).toFun (middlePoint 0)
  let V : Opens Z.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  obtain ⟨e, he⟩ := exists_isEnds_component ho (V := V) rfl
  exact ⟨V, rfl, isConnected_iff_connectedSpace.1 isConnected_connectedComponent,
    ⟨⟨x, mem_connectedComponent⟩, ModelWithCorners.boundary_open.ge (h.seams b s).arc.2.1⟩, _,
    inferInstance, e, he, hBD.not_exceptional h b hβ hs⟩

/-- Seams of discs with at least three seams are not constant. -/
theorem mk_arc_seams_notMem_constantArcs {s : Fin γ.numOpen}
    (hs : D.next (D.next (.inl s)) ≠ .inl s) :
    (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∉ constantArcs _ := by
  obtain ⟨o, ho⟩ := Z.exists_isComplexOrientation b
  obtain ⟨V, hV, _, hb, ι, _, e, he, hex⟩ := hBD.exists_component h hβ b ho hs
  have hV' : range (Subtype.val : V → Z.carrier) = V := Subtype.range_coe
  have hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : V → Z.carrier) :=
    isLocalDiffeomorph_subtype_val V
  have hgc : IsClosed (range (Subtype.val : V → Z.carrier)) :=
    hV' ▸ hV ▸ isClosed_connectedComponent
  obtain ⟨l, hl, hp, -⟩ := hBD.exists_isPolygonal h b hβ hg Subtype.val_injective hgc
    fun t z ht => hBD.next_next_ne h b hs (hV.le (hV'.le ht))
  refine fun hc => he.mk_arc_notMem_constantArcs one_lt_two hb hex hp
    ⟨s, hV'.ge (hV.ge mem_connectedComponent)⟩
    (mem_constantArcs_of_mapArcs hg Subtype.val_injective hgc ?_)
  rwa [mapArcs_arc hg Subtype.val_injective, hl]

/-- **The order of the seams** of discs with at least three seams is determined by the classes of
the seams. -/
theorem next_eq_of_mk_eq {B' : SurfaceFamily α γ' 0} {D' : SurfaceFamily γ' β 0}
    {Z' : SurfaceFamily α β 0} {i' j'} (hBD' : AreStripsDiscs B' D')
    (h' : IsComposite B' D' Z' i' j') {φ} (hφ : IsSmoothIso Z Z' φ)
    (hA : arcClasses (h'.seams b) ⊆ hφ.isEmbeddingFamily.arcs ''
      (constantArcs _ ∪ arcClasses (h.seams b))) {s t : Fin γ.numOpen} {s' t' : Fin γ'.numOpen}
    (hs : D.next (D.next (.inl s)) ≠ .inl s) (hs' : D'.next (D'.next (.inl s')) ≠ .inl s')
    (h1 : hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc)
    (h2 : hφ.isEmbeddingFamily.arcs (.mk (h.seams b t).arc) = .mk (h'.seams b t').arc)
    (hst : D.next (.inl s) = .inl t) : D'.next (.inl s') = .inl t' := by
  obtain ⟨o, ho⟩ := Z.exists_isComplexOrientation b
  obtain ⟨o', ho'⟩ := Z'.exists_isComplexOrientation b
  obtain ⟨V, hV, _, hb, ι, _, e, he, hex⟩ := hBD.exists_component h hβ b ho hs
  have hφb := hφ.isEmbeddingFamily.isLocalDiffeomorph_apply b
  have hφo := hφ.isEmbeddingFamily.isOpenEmbedding b
  let Φ : Z.carrier ≃ₜ Z'.carrier := hφo.toHomeomorphOfSurjective (hφ.surjective b)
  have hV' : range (Subtype.val : V → Z.carrier) = V := Subtype.range_coe
  have hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : V → Z.carrier) :=
    isLocalDiffeomorph_subtype_val V
  have hgc : IsClosed (range (Subtype.val : V → Z.carrier)) :=
    hV' ▸ hV ▸ isClosed_connectedComponent
  let f : V → Z'.carrier := φ b ∘ Subtype.val
  have hg' : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f := fun x =>
    IsLocalDiffeomorphAt.comp (hf := hg x) (hg := hφb _)
  have hgi' : Injective f := (hφ.injective b).comp Subtype.val_injective
  have hr' : range f = φ b '' V := by rw [range_comp, hV']
  have hgc' : IsClosed (range f) := by
    rw [hr']
    exact Φ.isClosedMap _ (hV' ▸ hgc)
  have hro' := (isOpenEmbedding_of_isLocalDiffeomorph hg' hgi').isOpen_range
  rw [← hφ.isEmbeddingFamily.mapArcs_eq_arcs b] at h1 h2 hA
  have hm : ∀ {x y}, JoinedIn ((𝓡∂ 2).boundary Z'.carrier) x y → x ∈ range f → y ∈ range f :=
    fun hxy hx =>
      IsClopen.connectedComponent_subset ⟨hgc', hro'⟩ hx
        (pathComponent_subset_component _ hxy.joined)
  have hm' : ∀ {x}, x ∈ V ↔ φ b x ∈ range f := fun {x} => by
    rw [hr', (hφ.injective b).mem_set_image]
    rfl
  -- the seams of both surfaces as strips of the component
  obtain ⟨l, hl, hp, hf⟩ := hBD.exists_isPolygonal h b hβ hg Subtype.val_injective hgc
    fun t z ht => hBD.next_next_ne h b hs (hV.le (hV'.le ht))
  have hs'V : (h'.seams b s').toFun (middlePoint 0) ∈ range f :=
    hm (ArcClass.joinedIn_of_mk_eq_mk h1) (hm'.1 (hV.ge mem_connectedComponent))
  obtain ⟨l', hl', hp', hf'⟩ := hBD'.exists_isPolygonal h' b hβ hg' hgi' hgc' fun t z ht =>
    hBD'.next_next_ne h' b hs'
      ((isPreconnected_range hg'.contMDiff.continuous).subset_connectedComponent hs'V ht)
  have hcl : ∀ k, mapArcs hφb (.mk (h.seams b k.1).arc) = mapArcs hg' (.mk (l k).arc) := fun k => by
    rw [← hl]
    rfl
  have hcl' : ∀ k, (.mk (h'.seams b k.1).arc : ArcClass _) = mapArcs hg' (.mk (l' k).arc) :=
    fun k => by
      rw [← hl']
      rfl
  have hinj := injective_mapArcs hg' hgi' hgc'
  have key : ∀ u A, mapArcs hφb (.mk (h.seams b u).arc) = mapArcs hg' A →
      ∃ k, k.1 = u ∧ A = .mk (l k).arc := fun u A hA => by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective A
    have hu : (h.seams b u).toFun (middlePoint 0) ∈ V :=
      hm'.2 (hm (ArcClass.joinedIn_of_mk_eq_mk hA).symm ⟨_, rfl⟩)
    exact ⟨⟨u, hV'.ge hu⟩, rfl, hinj (hA.symm.trans (hcl ⟨u, hV'.ge hu⟩))⟩
  have hsub : arcClasses l' ⊆ arcClasses l := by
    have h3 : ∀ k, .mk (l' k).arc ∈ arcClasses l := fun k => by
      obtain ⟨A, hA | hA, hk⟩ := hA (mem_iUnion.2 ⟨k.1, .inl rfl⟩)
      · refine (he.mk_arc_notMem_constantArcs one_lt_two hb hex hp' k
          (mem_constantArcs_of_mapArcs hg' hgi' hgc' ?_)).elim
        rw [← hcl', ← hk]
        exact ArcClass.image_constantArcs_subset _ _ (mem_image_of_mem _ hA)
      · obtain ⟨u, rfl | rfl⟩ := mem_iUnion.1 hA
        · obtain ⟨k', -, hk'⟩ := key u _ (hk.trans (hcl' k))
          exact mem_iUnion.2 ⟨k', .inl hk'⟩
        · obtain ⟨k', -, hk'⟩ := key u (.reverse (.mk (l' k).arc))
            ((ArcClass.reverse_reverse _).symm.trans ((congrArg ArcClass.reverse
              ((ArcClass.map_reverse _ _ _).symm.trans (hk.trans (hcl' k)))).trans
                (ArcClass.map_reverse _ _ _).symm))
          exact mem_iUnion.2 ⟨k', .inr (by
            rw [mem_singleton_iff, ← hk', ArcClass.reverse_reverse])⟩
    refine iUnion_subset fun k => ?_
    rintro _ (rfl | rfl)
    exacts [h3 k, reverse_mem_arcClasses (h3 k)]
  obtain ⟨k₁, rfl, hk₁⟩ := key s (.mk (l' ⟨s', hs'V⟩).arc) (h1.trans (hcl' ⟨s', hs'V⟩))
  obtain ⟨k₂, hk₂⟩ := hp.exists_follows k₁
  obtain rfl : k₂.1 = t := Sum.inl_injective (((hf _ _).1 hk₂).symm.trans hst)
  have ht'V : (h'.seams b t').toFun (middlePoint 0) ∈ range f :=
    hm (ArcClass.joinedIn_of_mk_eq_mk h2) (hm'.1 (hV'.le k₂.2))
  refine (hf' ⟨s', hs'V⟩ ⟨t', ht'V⟩).1 (he.follows_of_mk_eq one_lt_two hb hex hp (fun k => ?_) hp'
    (fun k => ?_) hsub hk₁ (hinj ?_) hk₂)
  · exact (l k).preserves_of_map hg Subtype.val_injective (o.restrictOpens_preserves V)
      (hl k ▸ h.preserves_seams b ho k)
  · exact (l' k).preserves_of_map hg' hgi' (fun x => (hφ.isSmoothEmbedding.preservesAt ho ho'
      _).comp (o.restrictOpens_preserves V x) ((hφb _).mdifferentiableAt (by simp))
        ((hg _).mdifferentiableAt (by simp))) (hl' k ▸ h'.preserves_seams b ho' k)
  · rw [← hcl', ← h2, hcl]

end AreStripsDiscs

end SurfaceFamily

end StatementNotions.OpenModuli
