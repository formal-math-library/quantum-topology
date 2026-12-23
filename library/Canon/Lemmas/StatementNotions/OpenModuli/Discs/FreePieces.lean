/-
Discs without open boundaries in surfaces that are glued from strips and discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FewEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.IsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.PieceArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.StripsDiscs

/-!
# Discs without open boundaries in glued surfaces

Let two surfaces be glued from strips and discs. An isomorphism between them that carries the seams
to each other, up to homotopy, also carries the discs without open boundaries to each other. So
these discs have the same branes.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.exists_endsAt_eq_empty`: the discs without
  open boundaries correspond.
* `StatementNotions.OpenModuli.SurfaceFamily.IsDiscs.free_eq`: their branes are the same.
-/

open ChainFactorization Set Function Topology Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- If the image of a component lies in an open piece, it lies in the image of a component. -/
theorem mem_connectedComponent_of_image_subset {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : Continuous f)
    (hg : IsOpenEmbedding g) {x x' : X} {y y' : Y} (h : f '' connectedComponent x ⊆ range g)
    (hx : x' ∈ connectedComponent x) (hy : f x = g y) (hy' : f x' = g y') :
    y' ∈ connectedComponent y :=
  ((isPreconnected_connectedComponent.image f hf.continuousOn).preimage_of_isOpenMap hg.injective
    hg.isOpenMap h).subset_connectedComponent ⟨x, mem_connectedComponent, hy⟩ ⟨x', hx, hy'⟩

namespace SurfaceFamily

variable {L : Type u} {α β γ γ' : OpenClosedBoundary L} {D : SurfaceFamily γ β 0}
  {D' : SurfaceFamily γ' β 0} {Z Z' : SurfaceFamily α β 0}

/-- A component of the second piece without open boundaries is a component of the glued surface. -/
theorem IsComposite.mem_connectedComponent_iff {B : SurfaceFamily α γ 0} {i j}
    (h : IsComposite B D Z i j) (b : ExtendedSimplex 0) {x y : D.carrier} (hx : D.endsAt x = ∅) :
    j b y ∈ connectedComponent (j b x) ↔ y ∈ connectedComponent x := by
  have : LocallyConnectedSpace D.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) D.carrier
  refine ⟨fun hy => ?_, fun hy => (h.right.isEmbeddingFamily.isOpenEmbedding
    b).continuous.image_connectedComponent_subset x ⟨y, hy, rfl⟩⟩
  obtain ⟨w, ⟨⟩, -⟩ | ⟨w, hw, hw'⟩ := (h.isClopen_image_union (b := b) isClopen_empty
    isClopen_connectedComponent fun k z => iff_of_false id fun hz =>
      hx.le ((mem_endsAt_iff (e := .inl k) b z).2 hz)).connectedComponent_subset
        (.inr ⟨x, mem_connectedComponent, rfl⟩) hy
  exact h.right.injective b hw' ▸ hw

/-- **Discs without open boundaries correspond** under an isomorphism of glued surfaces that carries
seams to seams. -/
theorem AreStripsDiscs.exists_endsAt_eq_empty {B : SurfaceFamily α γ 0} {i j}
    {B' : SurfaceFamily α γ' 0} {i' j'} (h : IsComposite B D Z i j)
    (hBD' : AreStripsDiscs B' D') (h' : IsComposite B' D' Z' i' j') (hβ : β.numOpen = 0) {φ}
    (hφ : IsSmoothIso Z Z' φ) (b : ExtendedSimplex 0) {f : Fin γ.numOpen ≃ Fin γ'.numOpen}
    (hf : ∀ s, hφ.isEmbeddingFamily.arcs (h.right.isEmbeddingFamily.arcs
        (.mk (D.collarStrip b (.inl s)).arc)) =
      h'.right.isEmbeddingFamily.arcs (.mk (D'.collarStrip b (.inl (f s))).arc)) {x : D.carrier}
    (hx : D.endsAt x = ∅) : ∃ x', D'.endsAt x' = ∅ ∧ φ b (j b x) = j' b x' := by
  have hn : ∀ s w, j b (D.incoming s b w) ∉ connectedComponent (j b x) := fun s w hw =>
    hx.le ((mem_endsAt_iff (e := .inl s) b w).2 ((h.mem_connectedComponent_iff b hx).1 hw))
  have hn' : ∀ s, j' b (D'.incoming s b (middlePoint 0)) ∉ connectedComponent (φ b (j b x)) :=
    fun s hs => by
      obtain ⟨s, rfl⟩ := f.surjective s
      have h1 := hf s
      rw [← h.right.isEmbeddingFamily.mapArcs_eq_arcs b,
        ← h'.right.isEmbeddingFamily.mapArcs_eq_arcs b,
        ← hφ.isEmbeddingFamily.mapArcs_eq_arcs b] at h1
      have h2 := pathComponent_subset_component _ (ArcClass.joinedIn_of_mk_eq_mk h1).joined
      refine hn s (middlePoint 0) ((hφ.mem_connectedComponent_iff b).1 ?_)
      exact (connectedComponent_eq hs).ge ((connectedComponent_eq h2).le mem_connectedComponent)
  have hB : φ b (j b x) ∉ range (i' b) := by
    rintro ⟨u, hu⟩
    obtain ⟨s, hs⟩ : ∃ s, .inr s ∈ B'.endsAt u := by
      obtain ⟨k | s, hk⟩ := (hBD'.left u).2
      · obtain ⟨s, hs⟩ := Sum.isRight_iff.1 (hBD'.isRight_next k)
        exact ⟨s, hs ▸ next_mem_endsAt hk⟩
      · exact ⟨s, hk⟩
    refine hn' s ?_
    rw [← hu, ← (h'.eq_iff b _ _).2 ⟨s, middlePoint 0, rfl, rfl⟩]
    exact (h'.left.isEmbeddingFamily.isOpenEmbedding b).continuous.image_connectedComponent_subset u
      ⟨_, (mem_endsAt_iff (e := .inr s) b _).1 hs, rfl⟩
  obtain ⟨y, hy⟩ := (h'.mem_range b _).resolve_left hB
  refine ⟨y, eq_empty_of_forall_notMem fun e he => ?_, hy.symm⟩
  rcases e with s | k
  · refine hn' s (hy ▸ ?_)
    exact (h'.right.isEmbeddingFamily.isOpenEmbedding b).continuous.image_connectedComponent_subset
      y ⟨_, (mem_endsAt_iff (e := .inl s) b _).1 he, rfl⟩
  · exact (hβ ▸ k).elim0

/-- The branes of corresponding discs without open boundaries. -/
theorem IsDiscs.free_eq {j : ExtendedSimplex 0 → D.carrier → Z.carrier}
    {j' : ExtendedSimplex 0 → D'.carrier → Z'.carrier} (hj : IsSmoothEmbedding D Z j)
    (hj' : IsSmoothEmbedding D' Z' j') {φ} (hφ : IsSmoothIso Z Z' φ) (b : ExtendedSimplex 0)
    (h : ∀ x, D.endsAt x = ∅ → ∃ x', D'.endsAt x' = ∅ ∧ φ b (j b x) = j' b x')
    (h' : ∀ x', D'.endsAt x' = ∅ → ∃ x, D.endsAt x = ∅ ∧ φ b (j b x) = j' b x')
    {π s π' s'} (hD : D.IsDiscs π s) (hD' : D'.IsDiscs π' s') : s = s' := by
  obtain ⟨m, x, hx, hx', rfl⟩ := hD.exists_free
  obtain ⟨m', y, hy, hy', rfl⟩ := hD'.exists_free
  have hψ : IsOpenEmbedding (φ b ∘ j b) :=
    (hφ.isEmbeddingFamily.isOpenEmbedding b).comp (hj.isEmbeddingFamily.isOpenEmbedding b)
  have hψ' := hj'.isEmbeddingFamily.isOpenEmbedding b
  choose u hu hxu using fun k => h (x k) ((hx' _).2 ⟨k, mem_connectedComponent⟩)
  choose σ hσ using fun k => (hy' _).1 (hu k)
  have hσ' : Bijective σ := by
    refine ⟨fun k l hkl => hx k l ?_, fun l => ?_⟩
    · refine mem_connectedComponent_of_image_subset hψ'.continuous hψ ?_ ?_ (hxu k).symm
        (hxu l).symm
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨w, -, hw⟩ := h' v ((hy' v).2 ⟨σ k, connectedComponent_eq (hσ k) ▸ hv⟩)
        exact ⟨w, hw⟩
      · rw [← connectedComponent_eq (hσ k), hkl]
        exact hσ l
    · obtain ⟨w, hw, hwy⟩ := h' (y l) ((hy' _).2 ⟨l, mem_connectedComponent⟩)
      obtain ⟨k, hk⟩ := (hx' w).1 hw
      refine ⟨k, (hy _ _ ?_).symm⟩
      rw [connectedComponent_eq (mem_connectedComponent_of_image_subset hψ.continuous hψ' ?_
        ((connectedComponent_eq hk).le mem_connectedComponent) hwy (hxu k))]
      · exact (connectedComponent_eq (hσ k)).le mem_connectedComponent
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨v', -, hv'⟩ := h v ((hx' v).2 ⟨k, connectedComponent_eq hk ▸ hv⟩)
        exact ⟨v', hv'.symm⟩
  have hl : ∀ k, D'.label (y (σ k)) = D.label (x k) := fun k => by
    have h1 := (hφ.isEmbeddingFamily.mem_boundary_iff b).2
      ((hj.isEmbeddingFamily.mem_boundary_iff b).2 (x k).2)
    have h2 : u k ∈ (𝓡∂ 2).boundary D'.carrier :=
      (hj'.isEmbeddingFamily.mem_boundary_iff b).1 (hxu k ▸ h1)
    rw [← label_eq_of_endsAt_eq_empty (y := ⟨u k, h2⟩) (hD'.simplyConnectedSpace _)
      ((hy' _).2 ⟨σ k, mem_connectedComponent⟩) (hσ k),
      ← hj'.2.2 b ⟨u k, h2⟩ ⟨_, h1⟩ (hxu k).symm, hφ.isSmoothEmbedding.2.2 b
        ⟨_, (hj.isEmbeddingFamily.mem_boundary_iff b).2 (x k).2⟩ ⟨_, h1⟩ rfl, hj.2.2 b (x k) _ rfl]
  rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective σ hσ'), Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => (hl k).symm

end SurfaceFamily

end StatementNotions.OpenModuli
