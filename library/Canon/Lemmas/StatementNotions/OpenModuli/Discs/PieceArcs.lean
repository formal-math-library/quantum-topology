/-
The arcs of a piece of a glued surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.ComponentSides
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Seams
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcsOff

/-!
# The arcs of a piece of a glued surface

Let a surface be glued from two surfaces with simply connected components, so that the arcs between
the pieces do not cut off discs. Arcs of one piece have the same class in the surface only if they
have the same class in the piece or belong to its least filling system.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.mk_mem_leastArcs_of_components`: arcs between the sides
  of an open boundary.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.isClopen_image_union`: components of a glued
  surface.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.subset_of_image_subset`: arcs of a piece.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- Arcs between the sides of an open boundary belong to the least filling system. -/
theorem mk_mem_leastArcs_of_components {X : SurfaceFamily α β n}
    (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x))
    {a : Arcs ((𝓡∂ 2).boundary X.carrier)} {e : Fin α.numOpen ⊕ Fin β.numOpen} {s t : Bool}
    (h0 : ConnectedComponents.mk (⟨a.1 0, a.2.1⟩ : (𝓡∂ 2).boundary X.carrier) = X.side e s)
    (h1 : ConnectedComponents.mk (⟨a.1 1, a.2.2⟩ : (𝓡∂ 2).boundary X.carrier) = X.side e t) :
    .mk a ∈ X.leastArcs := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨h2, h3⟩ := X.mk_arc_collarStrip_eq_side b e
  by_cases hst : s = t
  · have h4 := mk_eq_mk_iff_joinedIn.1 (h0.trans (hst ▸ h1.symm))
    exact .inl ⟨⟨a.1 0, a.2.1⟩, ArcClass.mk_eq_mk_of_components hX (.refl a.2.1) h4⟩
  rw [leastArcs_eq b]
  refine .inr (mem_iUnion.2 ⟨e, ?_⟩)
  cases s <;> cases t <;> first | exact (hst rfl).elim | skip
  · have h4 := mk_eq_mk_iff_joinedIn.1 (h0.trans h3.symm)
    have h5 := mk_eq_mk_iff_joinedIn.1 (h1.trans h2.symm)
    exact .inr (ArcClass.mk_eq_mk_of_components (γ' := ArcClass.reversePath _) hX
      (by simpa [ArcClass.reversePath] using h4) (by simpa [ArcClass.reversePath] using h5))
  · exact .inl (ArcClass.mk_eq_mk_of_components hX (mk_eq_mk_iff_joinedIn.1 (h0.trans h2.symm))
      (mk_eq_mk_iff_joinedIn.1 (h1.trans h3.symm)))

namespace IsComposite

variable {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}
  {b : ExtendedSimplex n} (h : IsComposite B D Z i j)

include h

/-- Unions of components of the pieces that meet along the same seams are unions of components of
the glued surface. -/
theorem isClopen_image_union {U : Set B.carrier} {V : Set D.carrier} (hU : IsClopen U)
    (hV : IsClopen V) (hUV : ∀ k z, B.outgoing k b z ∈ U ↔ D.incoming k b z ∈ V) :
    IsClopen (i b '' U ∪ j b '' V) := by
  have hi := h.left.isEmbeddingFamily.isOpenEmbedding b
  have hj := h.right.isEmbeddingFamily.isOpenEmbedding b
  refine ⟨isOpen_compl_iff.1 ?_, (hi.isOpenMap _ hU.isOpen).union (hj.isOpenMap _ hV.isOpen)⟩
  convert (hi.isOpenMap _ hU.compl.isOpen).union (hj.isOpenMap _ hV.compl.isOpen) using 1
  ext w
  rw [mem_compl_iff, mem_union, mem_union, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h.mem_range b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [.inl ⟨x, fun hx => h1 ⟨x, hx, rfl⟩, rfl⟩, .inr ⟨y, fun hy => h2 ⟨y, hy, rfl⟩, rfl⟩]
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨fun h1 => hx ((h.left.injective b).mem_set_image.1 h1), ?_⟩
      rintro ⟨y, hy, h1⟩
      obtain ⟨k, z, rfl, rfl⟩ := (h.eq_iff b _ _).1 h1.symm
      exact hx ((hUV k z).2 hy)
    · refine ⟨?_, fun h1 => hy ((h.right.injective b).mem_set_image.1 h1)⟩
      rintro ⟨x, hx, h1⟩
      obtain ⟨k, z, rfl, rfl⟩ := (h.eq_iff b _ _).1 h1
      exact hy ((hUV k z).1 hx)

variable (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
  (hD : ∀ y : D.carrier, SimplyConnectedSpace (connectedComponent y))
  (hs : ∀ k k', D.next (.inl k) = .inl k → B.next.SameCycle (.inr k) (.inr k') → k' = k)

include hB hD hs

/-- A disc with one open boundary, glued to a disc without other boundaries of this kind, is all of
the second piece in its component. -/
theorem mem_connectedComponent_of_next_eq {k : Fin γ.numOpen} (hk : D.next (.inl k) = .inl k)
    {y : D.carrier} {z : halfAnnulus}
    (hy : j b y ∈ connectedComponent (j b (D.incoming k b z))) :
    y ∈ connectedComponent (D.incoming k b z) := by
  have h1 : ∀ k' z', B.outgoing k' b z' ∈ connectedComponent (B.outgoing k b z) ↔
      D.incoming k' b z' ∈ connectedComponent (D.incoming k b z) := fun k' z' => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain rfl := hs k k' hk (sameCycle_next_of_mem (b := b) (hB _) hz)
      exact D.collarStrip_mem_connectedComponent b (.inl k') z z'
    · obtain ⟨m, hm⟩ := sameCycle_next_of_mem (b := b) (e := .inl k) (e' := .inl k') (hD _) hz
      obtain rfl := Sum.inl_injective ((Function.IsFixedPt.perm_zpow hk m).symm.trans hm)
      exact B.collarStrip_mem_connectedComponent b (.inr k) z z'
  rcases (h.isClopen_image_union isClopen_connectedComponent isClopen_connectedComponent
    h1).connectedComponent_subset (.inr (mem_image_of_mem _ mem_connectedComponent)) hy with
      ⟨x, hx, h2⟩ | h2
  · obtain ⟨k', z', rfl, rfl⟩ := (h.eq_iff b _ _).1 h2
    exact (h1 _ _).1 hx
  · exact ((h.right.injective b).mem_set_image).1 h2

/-- **The arcs of a piece.** If no seam cuts off a disc, different classes of arcs of a piece that
are not in its least filling system are different in the glued surface, where they are no classes of
arcs of the other piece either. -/
theorem subset_of_image_subset (hσ : ∀ k, B.next (.inr k) ≠ .inr k)
    {A A' : Set (ArcClass ((𝓡∂ 2).boundary D.carrier))} (hA' : D.leastArcs ⊆ A')
    (hA : h.right.isEmbeddingFamily.arcs '' A ⊆
      range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs '' A') : A ⊆ A' := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨f, hf, g, hg, hfi, hgi, hd, hr, hfA, hgA, -, hgj, -, -⟩ := h.exists_disjoint_pieces b
  have hfo := (isOpenEmbedding_of_isLocalDiffeomorph hf hfi).isOpen_range
  have hge := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  have hP : h.offSeams b ⊆ range g ∪ range f := fun z hz => not_not.1 fun h' =>
    hz.2 (hr ▸ fun h'' => h' (union_comm _ _ ▸ h''))
  have hoff : ∀ {z}, z ∈ range f ∪ range g → z ∉ ⋃ k, range (h.seams b k).arc.1 := fun hz => by
    rw [hr]
    exact not_not.2 hz
  have hgP : g ⁻¹' h.offSeams b = (𝓡∂ 2).boundary D.carrier := h.preimage_offSeams b hg
    (disjoint_left.2 fun _ hz => hoff (.inr hz))
  have core : ∀ (c : Arcs ((𝓡∂ 2).boundary D.carrier)) (c' : Arcs ((𝓡∂ 2).boundary Z.carrier)),
      mapArcs hg (.mk c) = .mk c' → (∀ t, c'.1 t ∈ range f ∪ range g) → .mk c ∈ D.leastArcs ∨
        JoinedIn (h.offSeams b) (g (c.1 0)) (c'.1 0) ∧
          JoinedIn (h.offSeams b) (g (c.1 1)) (c'.1 1) := by
    intro c c' hc hc'
    by_cases hm : ∃ k, D.next (.inl k) = .inl k ∧
        D.incoming k b (middlePoint 0) ∈ connectedComponent (c.1 0)
    · obtain ⟨k, hk, hkc⟩ := hm
      have h2 := (isPreconnected_range c.1.continuous).subset_connectedComponent (mem_range_self 0)
        (mem_range_self 1)
      have h3 : ∀ y : (𝓡∂ 2).boundary D.carrier, connectedComponent y.1 =
          connectedComponent (c.1 0) → ConnectedComponents.mk y = D.side (.inl k) false :=
        fun y hy => by
          obtain ⟨e, ⟨m, rfl⟩, he⟩ := exists_side_eq_mk (b := b) (e := .inl k)
            (z := middlePoint 0) (hD y.1) (hy ▸ hkc)
          rw [(Function.IsFixedPt.perm_zpow hk m : _ = _)] at he
          exact he.symm
      exact .inl (mk_mem_leastArcs_of_components hD (h3 ⟨_, c.2.1⟩ rfl)
        (h3 ⟨_, c.2.2⟩ (connectedComponent_eq h2).symm))
    · refine (joinedIn_or_joinedIn_of_mk_eq_mk (κ := h.seams b) (δ := 1) one_ne_zero ?_ hc
        (fun t => hoff (.inr ⟨_, rfl⟩)) (fun t => hoff (hc' t)) ?_).symm.imp ?_ id
      · rintro k k' z ⟨t, ht⟩
        exact congrArg Prod.fst (h.injective_seams b (a₁ := (k, _)) (a₂ := (k', _)) ht.symm)
      · rintro k hk s (rfl | rfl) hk'
        · exact hσ k (h.next_eq_self_of_joinedIn_left b one_ne_zero hk')
        · have h5 := h.next_eq_self_of_joinedIn_right b one_ne_zero hk'
          obtain ⟨y, hy, h6⟩ := hgj _ c.2.1
          refine hm ⟨k, h5, ?_⟩
          rw [connectedComponent_eq (pathComponent_subset_component _ h6.joined)]
          refine (connectedComponent_eq (h.mem_connectedComponent_of_next_eq hB hD hs h5
            (z := middlePoint 0) ?_)).le mem_connectedComponent
          rw [← hy]
          exact (connectedComponent_eq hk).le mem_connectedComponent
      · rintro ⟨k, s, -, t, ht, t', ht', h1, h2⟩
        exact mk_mem_leastArcs_of_components hD
          (mk_eq_side_of_joinedIn (b := b) (e := .inl k) (y := ⟨_, c.2.1⟩) hge (h.right.injective b)
            hgj hfo hd.symm hP hgP h1)
          (mk_eq_side_of_joinedIn (b := b) (e := .inl k) (y := ⟨_, c.2.2⟩) hge (h.right.injective b)
            hgj hfo hd.symm hP hgP h2)
  have hgb : ∀ {c z}, JoinedIn (h.offSeams b) (g c) z → ∃ y, g y = z ∧
      JoinedIn ((𝓡∂ 2).boundary D.carrier) c y := fun h1 => by
    rw [← hgP]
    exact exists_joinedIn_preimage hge hfo hd.symm hP h1
  intro a ha
  obtain ⟨c, rfl⟩ := ZerothHomotopy.mk_surjective a
  rcases hA (mem_image_of_mem _ ha) with ⟨a', h'⟩ | ⟨a', ha', h'⟩
  · obtain ⟨c', rfl⟩ := ZerothHomotopy.mk_surjective a'
    rw [← hfA, ← hgA] at h'
    refine hA' ((core c _ h'.symm fun t => .inl ⟨_, rfl⟩).resolve_right fun h1 => ?_)
    obtain ⟨y, hy, -⟩ := hgb h1.1
    exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨y, hy⟩
  · obtain ⟨c', rfl⟩ := ZerothHomotopy.mk_surjective a'
    rw [← hgA, ← hgA] at h'
    rcases core c _ h'.symm fun t => .inr ⟨_, rfl⟩ with h1 | h1
    · exact hA' h1
    · obtain ⟨y, hy, h2⟩ := hgb h1.1
      obtain ⟨y', hy', h3⟩ := hgb h1.2
      rwa [ArcClass.mk_eq_mk_of_components hD (hgi hy ▸ h2) (hgi hy' ▸ h3)]

end IsComposite

end StatementNotions.OpenModuli.SurfaceFamily
