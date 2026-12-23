/-
Disjoint unions of thick surfaces and of unions of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.IsDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Gluing

/-!
# Disjoint unions of unions of discs

The disjoint union of thick surfaces is thick, and that of unions of discs is a union of discs.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.unionEnds`: the open boundaries of a disjoint union.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.isThick`
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.isDiscs`
-/

open ChainFactorization Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

namespace StatementNotions.OpenModuli

/-- The components of an open and closed part of a space are components of the space. -/
theorem connectedComponent_apply_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (hc : IsClosed (range f)) (x : X) :
    connectedComponent (f x) = f '' connectedComponent x := by
  refine Subset.antisymm ?_ (hf.continuous.image_connectedComponent_subset x)
  have h : connectedComponent (f x) ⊆ range f :=
    IsClopen.connectedComponent_subset ⟨hc, hf.isOpen_range⟩ (mem_range_self x)
  rw [← image_preimage_eq_of_subset h]
  exact image_mono ((isPreconnected_connectedComponent.preimage_of_isOpenMap hf.injective
    hf.isOpenMap h).subset_connectedComponent mem_connectedComponent)

/-- An arc that begins in an open and closed part is an arc of this part. -/
theorem mk_mem_range_mapArcs {S P : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] {g : S → P}
    (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Injective g) (hgc : IsClosed (range g))
    {γ : Arcs ((𝓡∂ 2).boundary P)} (hγ : γ.1 0 ∈ range g) : .mk γ ∈ range (mapArcs hg) := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  choose f hf using fun t => (isPreconnected_range γ.1.continuous).subset_isClopen
    ⟨hgc, hgo.isOpen_range⟩ ⟨_, mem_range_self 0, hγ⟩ (mem_range_self t)
  have hb : ∀ t, γ.1 t ∈ (𝓡∂ 2).boundary P → f t ∈ (𝓡∂ 2).boundary S := fun t ht =>
    (hg.preimage_boundary (by simp)).le (by rwa [mem_preimage, hf])
  exact ⟨.mk ⟨⟨f, hgo.isInducing.continuous_iff.2 (γ.1.continuous.congr fun t => (hf t).symm)⟩,
    hb 0 γ.2.1, hb 1 γ.2.2⟩, congrArg _ (Subtype.ext (ContinuousMap.ext hf))⟩

namespace SurfaceFamily

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ}

/-- The open boundaries of a disjoint union are those of its parts. -/
def unionEnds : (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen) ≃
    Fin (α.union α').numOpen ⊕ Fin (β.union β').numOpen :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)

/-- Embeddings that respect the sides of the open boundaries respect their order. -/
theorem next_apply {X : SurfaceFamily α β n} {Z : SurfaceFamily α' β' n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} (hi : IsEmbeddingFamily i)
    {f : Fin α.numOpen ⊕ Fin β.numOpen → Fin α'.numOpen ⊕ Fin β'.numOpen}
    (hf : ∀ e, (f e).isRight = e.isRight)
    (h : ∀ e s, hi.mapParts (X.side e s) = Z.side (f e) s) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    Z.next (f e) = f (X.next e) :=
  next_eq_iff.2 (by
    rw [← h, ← h, hf, ← Sum.bnot_isRight, hf, Sum.bnot_isRight, side_next])

namespace IsUnion

variable {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
  {Z : SurfaceFamily (α.union α') (β.union β') n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j)

include h

/-- The parts of a union are complements of each other. -/
theorem compl_range_left (b : ExtendedSimplex n) : (range (i b))ᶜ = range (j b) := by
  ext z
  refine ⟨(h.mem_range b z).resolve_left, ?_⟩
  rintro ⟨y, rfl⟩ ⟨x, hx⟩
  exact h.ne b x y hx

/-- The first part of a union is closed. -/
theorem isClosed_range_left (b : ExtendedSimplex n) : IsClosed (range (i b)) :=
  isOpen_compl_iff.1 (h.compl_range_left b ▸
    (h.right.isEmbeddingFamily.isOpenEmbedding b).isOpen_range)

/-- The second part of a union is closed. -/
theorem isClosed_range_right (b : ExtendedSimplex n) : IsClosed (range (j b)) :=
  h.compl_range_left b ▸ (h.left.isEmbeddingFamily.isOpenEmbedding b).isOpen_range.isClosed_compl

/-- The arcs of a union are the arcs of its parts. -/
theorem range_arcs_union : range h.left.isEmbeddingFamily.arcs ∪
    range h.right.isEmbeddingFamily.arcs = univ := by
  refine eq_univ_of_forall fun c => ?_
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact (h.mem_range _ (γ.1 0)).imp
    (mk_mem_range_mapArcs _ (h.left.injective _) (h.isClosed_range_left _))
    (mk_mem_range_mapArcs _ (h.right.injective _) (h.isClosed_range_right _))

/-- The components of a union are simply connected if this holds for its parts. -/
theorem simplyConnectedSpace (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x))
    (hY : ∀ y : Y.carrier, SimplyConnectedSpace (connectedComponent y)) (z : Z.carrier) :
    SimplyConnectedSpace (connectedComponent z) := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily.isOpenEmbedding b
  have hj := h.right.isEmbeddingFamily.isOpenEmbedding b
  rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [connectedComponent_apply_of_isClosed hi (h.isClosed_range_left b)]
    have := hX x
    exact (hi.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace
  · rw [connectedComponent_apply_of_isClosed hj (h.isClosed_range_right b)]
    have := hY y
    exact (hj.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The ends of the first part of a union. -/
theorem ends_left (b : ExtendedSimplex n) (e : Fin α.numOpen ⊕ Fin β.numOpen)
    (z : EuclideanHalfSpace 2) : Z.ends b (unionEnds (.inl e)) z = i b (X.ends b e z) := by
  rcases e with k | k
  exacts [h.incoming_left k b _, h.outgoing_left k b _]

/-- The ends of the second part of a union. -/
theorem ends_right (b : ExtendedSimplex n) (e : Fin α'.numOpen ⊕ Fin β'.numOpen)
    (z : EuclideanHalfSpace 2) : Z.ends b (unionEnds (.inr e)) z = j b (Y.ends b e z) := by
  rcases e with k | k
  exacts [h.incoming_right k b _, h.outgoing_right k b _]

/-- The next open boundary in the first part of a union. -/
theorem next_left (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    Z.next (e.map (Fin.castAdd _) (Fin.castAdd _)) =
      (X.next e).map (Fin.castAdd _) (Fin.castAdd _) :=
  next_apply h.left.isEmbeddingFamily (by rintro (k | k) <;> rfl) h.mapParts_left e

/-- The next open boundary in the second part of a union. -/
theorem next_right (e : Fin α'.numOpen ⊕ Fin β'.numOpen) :
    Z.next (e.map (Fin.natAdd _) (Fin.natAdd _)) =
      (Y.next e).map (Fin.natAdd _) (Fin.natAdd _) :=
  next_apply h.right.isEmbeddingFamily (by rintro (k | k) <;> rfl) h.mapParts_right e

end IsUnion

section Discs

/-- The open boundaries of the components of an open and closed part of a surface. -/
theorem endsAt_apply_of_isClosed {X : SurfaceFamily α β 0} {Z : SurfaceFamily α' β' 0}
    {i : ExtendedSimplex 0 → X.carrier → Z.carrier} (hi : IsEmbeddingFamily i)
    {b : ExtendedSimplex 0} (hc : IsClosed (range (i b)))
    {f : Fin α.numOpen ⊕ Fin β.numOpen → Fin α'.numOpen ⊕ Fin β'.numOpen}
    (hf : ∀ e z, Z.ends b (f e) z = i b (X.ends b e z))
    (hr : ∀ k z, Z.ends b k z ∈ range (i b) → k ∈ range f) (x : X.carrier) :
    Z.endsAt (i b x) = f '' X.endsAt x := by
  have h1 := connectedComponent_apply_of_isClosed (hi.isOpenEmbedding b) hc x
  ext k
  constructor
  · rintro ⟨b', z, hz, hk⟩
    obtain rfl := Subsingleton.elim b b'
    rw [h1] at hk
    obtain ⟨k, rfl⟩ := hr k z (image_subset_range _ _ hk)
    rw [hf, (hi.injective b).mem_set_image] at hk
    exact ⟨k, ⟨b, z, hz, hk⟩, rfl⟩
  · rintro ⟨k, ⟨b', z, hz, hk⟩, rfl⟩
    obtain rfl := Subsingleton.elim b b'
    exact ⟨b, z, hz, hf k z ▸ h1 ▸ mem_image_of_mem _ hk⟩

variable {X : SurfaceFamily α β 0} {Y : SurfaceFamily α' β' 0}
  {Z : SurfaceFamily (α.union α') (β.union β') 0} {i : ExtendedSimplex 0 → X.carrier → Z.carrier}
  {j : ExtendedSimplex 0 → Y.carrier → Z.carrier} (h : IsUnion X Y Z i j)

include h

/-- The disjoint union of thick surfaces is thick. -/
theorem IsUnion.isThick (hX : X.IsThick) (hY : Y.IsThick) : Z.IsThick := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  obtain ⟨o', ho'⟩ := Y.exists_isComplexOrientation b
  obtain ⟨p, hp⟩ := Z.exists_isComplexOrientation b
  obtain ⟨R, e, hR, he, hXe⟩ := hX.exists_isEnds ho
  obtain ⟨R', e', hR', he', hYe⟩ := hY.exists_isEnds ho'
  let E : (Fin α.numOpen ⊕ Fin β.numOpen) ⊕ (Fin α'.numOpen ⊕ Fin β'.numOpen) →
      EuclideanHalfSpace 2 → Z.carrier := Sum.elim (fun k => i b ∘ e k) fun k => j b ∘ e' k
  have hE : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → E (unionEnds.symm k) z = Z.ends b k z := by
    intro k z hz hz'
    obtain ⟨k | k, rfl⟩ := unionEnds.surjective k <;> rw [Equiv.symm_apply_apply]
    exacts [(h.ends_left b k z ▸ congrArg (i b) (hXe k z hz hz')).symm,
      (h.ends_right b k z ▸ congrArg (j b) (hYe k z hz hz')).symm]
  refine ⟨min R R', p, fun k => E (unionEnds.symm k), lt_min hR hR', (isEnds hp).of_eqOn one_lt_two
    (fun k z hz hz' => hE k z hz (hz'.trans (by norm_num))) (fun k z hz hz' => ?_)
    (fun k z hz hz' => ?_) fun k k' z w hz hz' hw hw' hzw => ?_, fun b' k z hz hz' => ?_⟩
  · rcases unionEnds.symm k with k | k
    · exact (h.left.isSmoothEmbedding.comp_end ho hp he _ hz (lt_min_iff.1 hz').1).1
    · exact (h.right.isSmoothEmbedding.comp_end ho' hp he' _ hz (lt_min_iff.1 hz').2).1
  · rcases unionEnds.symm k with k | k
    · exact (h.left.isSmoothEmbedding.comp_end ho hp he _ hz (lt_min_iff.1 hz').1).2
    · exact (h.right.isSmoothEmbedding.comp_end ho' hp he' _ hz (lt_min_iff.1 hz').2).2
  · rw [← unionEnds.symm.injective.eq_iff]
    rw [lt_min_iff] at hz' hw'
    generalize unionEnds.symm k = k, unionEnds.symm k' = k' at hzw ⊢
    rcases k with k | k <;> rcases k' with k' | k'
    · exact (he.eq_of_eq _ _ _ _ hz hz'.1 hw hw'.1 (h.left.injective b hzw)).imp_left (congrArg _)
    · exact (h.ne b _ _ hzw).elim
    · exact (h.ne b _ _ hzw.symm).elim
    · exact (he'.eq_of_eq _ _ _ _ hz hz'.2 hw hw'.2 (h.right.injective b hzw)).imp_left
        (congrArg _)
  · obtain rfl := Subsingleton.elim b b'
    exact (hE k z hz hz').symm

/-- The disjoint union of unions of discs is a union of discs. -/
theorem IsUnion.isDiscs {s t : Multiset L} (hX : X.IsDiscs X.next s) (hY : Y.IsDiscs Y.next t) :
    Z.IsDiscs Z.next (s + t) := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  have hi := h.left.isEmbeddingFamily.isOpenEmbedding b
  have hj := h.right.isEmbeddingFamily.isOpenEmbedding b
  have h1 := connectedComponent_apply_of_isClosed hi (h.isClosed_range_left b)
  have h2 := connectedComponent_apply_of_isClosed hj (h.isClosed_range_right b)
  have hb := fun z => (h.left.isEmbeddingFamily.mem_boundary_iff b (x := z)).2
  have hb' := fun z => (h.right.isEmbeddingFamily.mem_boundary_iff b (x := z)).2
  have h3 : ∀ x, Z.endsAt (i b x) = (fun e => unionEnds (.inl e)) '' X.endsAt x := by
    refine endsAt_apply_of_isClosed h.left.isEmbeddingFamily (h.isClosed_range_left b)
      (h.ends_left b) ?_
    rintro k z ⟨x, hx⟩
    obtain ⟨k | k, rfl⟩ := unionEnds.surjective k
    exacts [⟨k, rfl⟩, (h.ne b _ _ (hx.trans (h.ends_right b k z))).elim]
  have h4 : ∀ y, Z.endsAt (j b y) = (fun e => unionEnds (.inr e)) '' Y.endsAt y := by
    refine endsAt_apply_of_isClosed h.right.isEmbeddingFamily (h.isClosed_range_right b)
      (h.ends_right b) ?_
    rintro k z ⟨y, hy⟩
    obtain ⟨k | k, rfl⟩ := unionEnds.surjective k
    exacts [(h.ne b _ _ ((h.ends_left b k z).symm.trans hy.symm)).elim, ⟨k, rfl⟩]
  refine ⟨h.simplyConnectedSpace hX.simplyConnectedSpace hY.simplyConnectedSpace, rfl, ?_⟩
  obtain ⟨n, x, hx, hx', rfl⟩ := hX.exists_free
  obtain ⟨m, y, hy, hy', rfl⟩ := hY.exists_free
  let w : Fin n ⊕ Fin m → (𝓡∂ 2).boundary Z.carrier :=
    Sum.elim (fun k => ⟨_, hb _ (x k).2⟩) fun k => ⟨_, hb' _ (y k).2⟩
  have h5 : ∀ k x', i b x' ∈ connectedComponent (w k).1 ↔
      k.elim (fun k => x' ∈ connectedComponent (x k).1) fun _ => False := by
    rintro (k | k) x'
    · exact h1 (x k) ▸ hi.injective.mem_set_image
    · exact iff_false_intro (h2 (y k) ▸ fun ⟨u, _, hu⟩ => h.ne b x' u hu.symm)
  have h6 : ∀ k y', j b y' ∈ connectedComponent (w k).1 ↔
      k.elim (fun _ => False) fun k => y' ∈ connectedComponent (y k).1 := by
    rintro (k | k) y'
    · exact iff_false_intro (h1 (x k) ▸ fun ⟨u, _, hu⟩ => h.ne b u y' hu)
    · exact h2 (y k) ▸ hj.injective.mem_set_image
  have h7 : ∀ k l, (w l).1 ∈ connectedComponent (w k).1 → k = l := by
    rintro (k | k) (l | l) hkl
    exacts [congrArg _ (hx k l ((h5 (.inl k) _).1 hkl)), ((h6 (.inl k) _).1 hkl).elim,
      ((h5 (.inr k) _).1 hkl).elim, congrArg _ (hy k l ((h6 (.inr k) _).1 hkl))]
  refine ⟨n + m, w ∘ finSumFinEquiv.symm, fun k l hkl => finSumFinEquiv.symm.injective
    (h7 _ _ hkl), fun z => ?_, ?_⟩
  · refine Iff.trans ?_ (finSumFinEquiv.symm.surjective.exists
      (p := fun k => z ∈ connectedComponent (w k).1))
    rcases h.mem_range b z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · simp [h3, hx', h5]
    · simp [h4, hy', h6]
  · have h8 := congrArg (Multiset.map fun k => Z.label (w k))
      (Multiset.map_univ_val_equiv (finSumFinEquiv (m := n) (n := m)).symm)
    rw [Multiset.map_map] at h8
    exact ((Multiset.map_disjSum _).trans (congrArg₂ (· + ·) (Multiset.map_congr rfl fun k _ =>
      h.left.isSmoothEmbedding.label b (x k) (w (.inl k)) rfl) (Multiset.map_congr rfl fun k _ =>
        h.right.isSmoothEmbedding.label b (y k) (w (.inr k)) rfl))).symm.trans h8.symm

end Discs

end SurfaceFamily

end StatementNotions.OpenModuli
