/-
The order of the seams of a component.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.CutOpen
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Seams
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.NextArc

/-!
# The order of the seams of a component

The seams in an open and closed part of a glued surface are strips of this part. If the discs of the
part have at least three seams, the seams cut it into pieces with at least three arcs.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.exists_isPolygonal`
-/

open Set Function Topology Manifold ChainFactorization OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Strips

variable {S P κ κ' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {g : S → P}
  (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Injective g) (hgc : IsClosed (range g))

include hgi hgc

/-- Classes of arcs of an open and closed part are different if they are so in the surface. -/
theorem injective_mapArcs : Injective (mapArcs hg) := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  intro A A' h
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective A'
  obtain ⟨Γ⟩ : Joined _ _ := Quotient.exact h
  let H : C(I × I, P) := ⟨fun z => (Γ z.1).1 z.2, by fun_prop⟩
  have h0 : ∀ t, H (0, t) = g (γ.1 t) := fun t => by simp [H]
  have h1 : ∀ t, H (1, t) = g (γ'.1 t) := fun t => by simp [H]
  choose f hf using fun z => (isPreconnected_range H.continuous).subset_isClopen
    ⟨hgc, hgo.isOpen_range⟩ ⟨_, ⟨(0, 0), rfl⟩, _, (h0 0).symm⟩ (mem_range_self z)
  refine ArcClass.mk_eq_mk_of_homotopy ⟨f, hgo.isInducing.continuous_iff.2
    (H.continuous.congr fun z => (hf z).symm)⟩ (fun t => hgi ((hf _).trans (h0 t)))
    (fun t => hgi ((hf _).trans (h1 t))) fun t => ?_
  simp only [← hg.preimage_boundary (by simp), mem_preimage, ContinuousMap.coe_mk, hf]
  exact (Γ t).2

/-- An arc of an open and closed part is constant if it is so in the surface. -/
theorem mem_constantArcs_of_mapArcs {A : ArcClass ((𝓡∂ 2).boundary S)}
    (hA : mapArcs hg A ∈ constantArcs ((𝓡∂ 2).boundary P)) :
    A ∈ constantArcs ((𝓡∂ 2).boundary S) := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective A
  obtain ⟨⟨x, hx⟩, h⟩ := hA
  obtain ⟨y, rfl, -⟩ := exists_joinedIn_preimage hgo hgc.isOpen_compl disjoint_compl_right
    (fun z _ => em _) (ArcClass.joinedIn_of_mk_eq_mk h).symm
  exact ⟨⟨y, (hg.preimage_boundary (by simp)).le hx⟩, injective_mapArcs hg hgi hgc h⟩

variable {l : κ → Strip S} {l' : κ' → Strip P} {τ : κ → κ'}

/-- Boundary points of an open and closed part that are joined off strips. -/
theorem joinedIn_iff_of_strips (hl : ∀ k, (l k).map hg hgi = l' (τ k))
    (hr : ∀ k' z, (l' k').toFun z ∈ range g → k' ∈ range τ) {x y : S} :
    JoinedIn ((𝓡∂ 2).boundary S \ ⋃ k, range (l k).arc.1) x y ↔
      JoinedIn ((𝓡∂ 2).boundary P \ ⋃ k, range (l' k).arc.1) (g x) (g y) := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  have hl' : ∀ k t, g ((l k).arc.1 t) = (l' (τ k)).arc.1 t := fun k t => by rw [← hl]; rfl
  have h1 : g ⁻¹' ((𝓡∂ 2).boundary P \ ⋃ i, range (l' i).arc.1) =
      (𝓡∂ 2).boundary S \ ⋃ i, range (l i).arc.1 := by
    rw [preimage_sdiff, hg.preimage_boundary (by simp), preimage_iUnion]
    refine congrArg _ (Subset.antisymm (iUnion_subset fun k' => ?_) (iUnion_subset fun k => ?_))
    · rintro x ⟨t, ht⟩
      obtain ⟨k, rfl⟩ := hr k' (middlePoint t) ⟨x, ht.symm⟩
      exact mem_iUnion.2 ⟨k, t, hgi ((hl' k _).trans ht)⟩
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨τ k, t, (hl' k _).symm⟩
  rw [← h1]
  refine ⟨fun h => (h.map hgo.continuous).mono (image_preimage_subset _ _), fun h => ?_⟩
  obtain ⟨y', hy, h⟩ := exists_joinedIn_preimage hgo hgc.isOpen_compl disjoint_compl_right
    (fun z _ => em _) h
  exact hgi hy ▸ h

end Strips

/-- **The seams of an open and closed part** cut it into pieces with at least three arcs, if the
discs of the part have at least three seams. -/
theorem SurfaceFamily.AreStripsDiscs.exists_isPolygonal {L : Type u} {α β γ : OpenClosedBoundary L}
    {n : ℕ} {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n} {i j}
    (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j) (b : ExtendedSimplex n)
    (hβ : β.numOpen = 0) {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {g : S → Z.carrier} (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Injective g)
    (hgc : IsClosed (range g)) (hs : ∀ s z, (h.seams b s).toFun z ∈ range g →
      D.next (D.next (.inl s)) ≠ .inl s) :
    ∃ l : {s // (h.seams b s).toFun (middlePoint 0) ∈ range g} → Strip S,
      (∀ k, (l k).map hg hgi = h.seams b k) ∧ IsPolygonal l 1 ∧
      ∀ k k', Follows l 1 k k' ↔ D.next (.inl k) = .inl k' := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  have hm : ∀ s z, (h.seams b s).toFun z ∈ range g → range (h.seams b s).toFun ⊆ range g :=
    fun s z hz => Strip.range_subset (V := ⟨range g, hgo.isOpen_range⟩) hgc _ hz
  choose l hl using fun k : {s // (h.seams b s).toFun (middlePoint 0) ∈ range g} =>
    Strip.exists_map_eq hg hgi _ (hm k _ k.2)
  have hr : ∀ s z, (h.seams b s).toFun z ∈ range g → s ∈ range
      (Subtype.val (p := fun s => (h.seams b s).toFun (middlePoint 0) ∈ range g)) := fun s z hz =>
    ⟨⟨s, hm s z hz (mem_range_self _)⟩, rfl⟩
  have hl' : ∀ k z, g ((l k).toFun z) = (h.seams b k).toFun z := fun k z => by rw [← hl]; rfl
  have hf : ∀ k k', Follows l 1 k k' ↔ D.next (.inl k) = .inl k' := fun k k' => by
    rw [Follows, joinedIn_iff_of_strips hg hgi hgc hl hr, hl', hl']
    exact h.joinedIn_seams_iff b one_ne_zero _ _
  refine ⟨l, hl, ⟨one_ne_zero, fun k k' z => ?_, fun k s hs' hj => ?_, fun k => ?_,
    fun k k' h1 h2 => ?_⟩, hf⟩
  · rintro ⟨t, ht⟩
    have h1 := congrArg g ht
    exact Subtype.ext (congrArg Prod.fst (h.injective_seams b (a₁ := (k'.1, _)) (a₂ := (k.1, _))
      (((hl' _ _).symm.trans h1).trans (hl' _ _)))).symm
  · rw [joinedIn_iff_of_strips hg hgi hgc hl hr, hl', hl'] at hj
    obtain rfl | rfl := hs'
    · exact hBD.next_ne _ (h.next_eq_self_of_joinedIn_left b one_ne_zero hj)
    · have h1 := h.next_eq_self_of_joinedIn_right b one_ne_zero hj
      exact hs _ _ k.2 (by rw [h1, h1])
  · obtain ⟨t, ht⟩ : ∃ t, D.next (.inl k) = .inl t := by
      rcases D.next (.inl k) with t | t
      exacts [⟨t, rfl⟩, (Fin.cast hβ t).elim0]
    have h1 := (h.joinedIn_seams_iff b one_ne_zero _ _).2 ht
    rw [← hl'] at h1
    obtain ⟨y, hy, -⟩ := exists_joinedIn_preimage hgo hgc.isOpen_compl disjoint_compl_right
      (fun z _ => em _) h1
    obtain ⟨k', rfl⟩ := hr t _ ⟨y, hy⟩
    exact ⟨k', (hf _ _).2 ht⟩
  · rw [hf] at h1 h2
    exact hs _ _ k.2 (by rw [h1, h2])

end StatementNotions.OpenModuli
