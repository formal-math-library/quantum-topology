/-
A surface is cut into strips and discs in one way.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Proofs.SeamClasses
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Types

/-!
# Reading strips and discs

A surface without outgoing open boundaries is glued from strips and discs, and the classes of the
seams are those of a filling system. Then the filling system determines the strips and discs: if a
smoothly isomorphic surface is glued along the same classes of arcs, the seams of the two surfaces
correspond to each other, in the same order.

The seams at the open boundaries correspond to each other because of the strips at these boundaries.
The other seams have different classes, so they correspond to each other because of their classes.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.eq_of_mk_eq`: different seams between
  discs have different classes.
* `StatementNotions.OpenModuli.SurfaceFamily.AreStripsDiscs.exists_boundaryIso`: the seams of
  isomorphic surfaces.
-/

open Set Function Topology Manifold ChainFactorization OpenClosedTFT
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Arcs of one class end at points that are joined in the boundary. -/
theorem ArcClass.joinedIn_one_of_mk_eq_mk {S : Type*} [TopologicalSpace S] {B : Set S}
    {γ γ' : Arcs B} (h : (.mk γ : ArcClass B) = .mk γ') : JoinedIn B (γ.1 1) (γ'.1 1) := by
  have h1 := ArcClass.joinedIn_of_mk_eq_mk (γ := reversePath γ) (γ' := reversePath γ')
    (congrArg ArcClass.reverse h)
  simpa [ArcClass.reversePath] using h1

namespace SurfaceFamily.IsComposite

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {B : SurfaceFamily α γ n}
  {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n} {i j} (h : IsComposite B D Z i j)
  (b : ExtendedSimplex n)

/-- The classes of the seams. -/
theorem arcs_arcClasses_collarStrip (hβ : β.numOpen = 0) :
    h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b) = arcClasses (h.seams b) := by
  rw [← h.right.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arcClasses _ (h.right.injective b)]
  refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset fun s => ?_)
  · rintro (s | s)
    exacts [subset_iUnion_of_subset s subset_rfl, (Fin.cast hβ s).elim0]
  · exact subset_iUnion_of_subset (.inl s) subset_rfl

/-- The branes at the ends of the seams. -/
theorem label_seams (s : Fin γ.numOpen) :
    Z.label ⟨(h.seams b s).arc.1 0, (h.seams b s).arc.2.1⟩ = γ.tgt s ∧
      Z.label ⟨(h.seams b s).arc.1 1, (h.seams b s).arc.2.2⟩ = γ.src s := by
  have h1 := mk_arc_collarStrip_eq_side D b (.inl s)
  exact ⟨(h.right.isSmoothEmbedding.label b _ _ rfl).trans (label_eq_of_mk_eq_side h1.1),
    (h.right.isSmoothEmbedding.label b _ _ rfl).trans (label_eq_of_mk_eq_side h1.2)⟩

end SurfaceFamily.IsComposite

/-- Points of the boundary that are joined in it have the same brane. -/
theorem SurfaceFamily.label_eq_of_joinedIn {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    {X : SurfaceFamily α β n} {x y : (𝓡∂ 2).boundary X.carrier}
    (h : JoinedIn ((𝓡∂ 2).boundary X.carrier) x y) : X.label x = X.label y :=
  X.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 (mk_eq_mk_iff_joinedIn.2 h).symm)

namespace SurfaceFamily.AreStripsDiscs

variable {L : Type u} {α β γ γ' : OpenClosedBoundary L} {B : SurfaceFamily α γ 0}
  {D : SurfaceFamily γ β 0} {Z : SurfaceFamily α β 0} {i j} (hBD : AreStripsDiscs B D)
  (h : IsComposite B D Z i j) (hβ : β.numOpen = 0) (b : ExtendedSimplex 0)

include hBD

/-- The ends of a seam of an annulus with one disc lie on different circles. -/
theorem not_joinedIn_boundary {s t : Fin γ.numOpen} (hst : B.next (.inr s) = .inr t)
    (hs : D.next (D.next (.inl s)) = .inl s) :
    ¬ JoinedIn ((𝓡∂ 2).boundary Z.carrier) ((h.seams b s).arc.1 0) ((h.seams b s).arc.1 1) := by
  have h1 := hBD.stable _ _ hs hst
  refine h.not_joinedIn_boundary b hst (by rw [← h1, hs]) fun h2 => hBD.next_ne (.inr s) ?_
  rw [hst, Sum.inl_injective (h1.symm.trans h2)]

include hβ

/-- The seams between discs are not constant. -/
theorem mk_arc_seams_notMem_constantArcs_of_next {s t : Fin γ.numOpen}
    (hst : B.next (.inr s) = .inr t) :
    (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∉ constantArcs _ := by
  by_cases hs : D.next (D.next (.inl s)) = .inl s
  · rintro ⟨x, hx⟩
    exact hBD.not_joinedIn_boundary h b hst hs ((ArcClass.joinedIn_of_mk_eq_mk hx).symm.trans
      (ArcClass.joinedIn_one_of_mk_eq_mk hx))
  · exact hBD.mk_arc_seams_notMem_constantArcs h hβ b hs

/-- The seams between discs have different classes. -/
theorem eq_of_mk_eq {s t u : Fin γ.numOpen} (hst : B.next (.inr s) = .inr t)
    (hu : (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) = .mk (h.seams b u).arc) :
    u = s := by
  have h2 : (h.seams b u).toFun (middlePoint 0) ∈
      connectedComponent ((h.seams b s).toFun (middlePoint 0)) :=
    pathComponent_subset_component _ (ArcClass.joinedIn_of_mk_eq_mk hu).joined
  by_cases hs : D.next (D.next (.inl s)) = .inl s
  · refine (hBD.eq_or_next_eq h b hs h2).resolve_right fun h3 => ?_
    obtain rfl := Sum.inl_injective ((hBD.stable _ _ hs hst).symm.trans h3)
    refine hBD.not_joinedIn_boundary h b hst hs ?_
    have h4 := ArcClass.joinedIn_of_mk_eq_mk (γ' := ArcClass.reversePath _) (hu.trans
      (h.mk_arc_seams_eq_reverse b (fun x => (hBD.left x).1) hst (by rw [← hst, hBD.next_next])))
    simpa [ArcClass.reversePath] using h4
  · obtain ⟨v, hv⟩ : ∃ v, D.next (.inl s) = .inl v := by
      rcases D.next (.inl s) with v | v
      exacts [⟨v, rfl⟩, (Fin.cast hβ v).elim0]
    have hid := (IsSmoothIso.refl Z).isEmbeddingFamily.arcs_eq_self (fun _ _ => rfl)
    have h3 := hBD.next_eq_of_mk_eq h hβ b hBD h (.refl Z) (fun A hA => ⟨A, .inr hA, hid A⟩) hs
      (hBD.next_next_ne h b hs h2) ((hid _).trans hu) (hid _) hv
    exact Sum.inl_injective (D.next.injective (h3.trans hv.symm))

omit hBD hβ in
/-- Seams at one disc lie in one component. -/
theorem seams_mem_connectedComponent {s t : Fin γ.numOpen} (hst : D.next (.inl s) = .inl t) :
    (h.seams b t).toFun (middlePoint 0) ∈
      connectedComponent ((h.seams b s).toFun (middlePoint 0)) := by
  have h1 := next_mem_endsAt (X := D) (e := .inl s) ((mem_endsAt_iff b (middlePoint 0)).2
    mem_connectedComponent)
  rw [hst, mem_endsAt_iff b (middlePoint 0)] at h1
  exact (h.right.isEmbeddingFamily.isOpenEmbedding b).continuous.mapsTo_connectedComponent _ h1

section Match

variable {B' : SurfaceFamily α γ' 0} {D' : SurfaceFamily γ' β 0} {Z' : SurfaceFamily α β 0} {i' j'}
  (hBD' : AreStripsDiscs B' D') (h' : IsComposite B' D' Z' i' j') {φ} (hφ : IsSmoothIso Z Z' φ)

include hBD'

/-- Every seam has the class of a seam of the other surface. -/
theorem exists_mk_eq (hA : hφ.isEmbeddingFamily.arcs '' arcClasses (h.seams b) ⊆
      constantArcs _ ∪ arcClasses (h'.seams b)) (s : Fin γ.numOpen) :
    ∃ s' : Fin γ'.numOpen, hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) =
      .mk (h'.seams b s').arc ∧ ∀ o, B.next (.inl o) = .inr s ↔ B'.next (.inl o) = .inr s' := by
  have hB := fun x => (hBD.left x).1
  have hB' := fun x => (hBD'.left x).1
  have hnn : ∀ {e e'}, B.next e = e' → B.next e' = e := fun {e e'} he => by rw [← he, hBD.next_next]
  have hnn' : ∀ {e e'}, B'.next e = e' → B'.next e' = e := fun {e e'} he => by
    rw [← he, hBD'.next_next]
  -- the seams at the ends of the surface
  have hout : ∀ {o s s'}, B.next (.inl o) = .inr s → B'.next (.inl o) = .inr s' →
      hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc := by
    intro o s s' hs hs'
    rw [h.mk_arc_seams_eq b hB hs (hnn hs), h'.mk_arc_seams_eq b hB' hs' (hnn' hs'),
      ← hφ.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arc _ (hφ.injective b)]
    exact congrArg (fun l : Strip Z'.carrier => ZerothHomotopy.mk l.arc)
      (Strip.ext (funext fun z => hφ.incoming o b z))
  have hin : ∀ {o s'}, B'.next (.inl o) = .inr s' → ∃ s, B.next (.inl o) = .inr s ∧
      hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc :=
    fun {o s'} hs' => by
      obtain ⟨s, hs⟩ := Sum.isRight_iff.1 (hBD.isRight_next o)
      exact ⟨s, hs, hout hs hs'⟩
  rcases hst : B.next (.inr s) with o | t
  · obtain ⟨s', hs'⟩ := Sum.isRight_iff.1 (hBD'.isRight_next o)
    refine ⟨s', hout (hnn hst) hs', fun o' => ⟨fun ho => ?_, fun ho => ?_⟩⟩
    · rw [Sum.inl_injective ((hnn ho).symm.trans hst), hs']
    · rw [Sum.inl_injective ((hnn' ho).symm.trans (hnn' hs')), hnn hst]
  · have hc : IsClosed (range (φ b)) := (hφ.surjective b).range_eq ▸ isClosed_univ
    have hφb := hφ.isEmbeddingFamily.isLocalDiffeomorph_apply b
    rw [← hφ.isEmbeddingFamily.mapArcs_eq_arcs b] at hA hin ⊢
    -- seams between discs do not have classes of seams at the ends
    have hne : ∀ {s t s' o}, B.next (.inr s) = .inr t →
        mapArcs hφb (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc →
          B'.next (.inl o) ≠ .inr s' := fun {s t s' o} hst hs' ho => by
      obtain ⟨s₀, h0, h1⟩ := hin ho
      obtain rfl := hBD.eq_of_mk_eq h hβ b hst
        (injective_mapArcs hφb (hφ.injective b) hc (hs'.trans h1.symm))
      exact Sum.inl_ne_inr ((hnn h0).symm.trans hst)
    have key : ∀ s', mapArcs hφb (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc →
        ∃ s', mapArcs hφb (.mk (h.seams b s).arc) = .mk (h'.seams b s').arc ∧
          ∀ o, B.next (.inl o) = .inr s ↔ B'.next (.inl o) = .inr s' := fun s' hs' =>
      ⟨s', hs', fun o => ⟨fun ho => (Sum.inl_ne_inr ((hnn ho).symm.trans hst)).elim,
        fun ho => (hne hst hs' ho).elim⟩⟩
    obtain ⟨s', hs' | hs'⟩ := mem_iUnion.1 ((hA (mem_image_of_mem _ (mem_iUnion.2
      ⟨s, .inl rfl⟩))).resolve_left fun h1 =>
        hBD.mk_arc_seams_notMem_constantArcs_of_next h hβ b hst
          (mem_constantArcs_of_mapArcs hφb (hφ.injective b) hc h1))
    · exact key s' hs'
    · rcases hst' : B'.next (.inr s') with o | t'
      · refine (hne (s := t) (t := s) (s' := s') (o := o) (hnn hst) ?_ (hnn' hst')).elim
        rw [h.mk_arc_seams_eq_reverse b hB hst (hnn hst)]
        exact (ArcClass.map_reverse _ _ _).trans ((congrArg ArcClass.reverse hs').trans
          (ArcClass.reverse_reverse _))
      · refine key t' (hs'.trans ?_)
        rw [h'.mk_arc_seams_eq_reverse b hB' hst' (hnn' hst')]

/-- Different seams have the classes of different seams. -/
theorem exists_injective (hA : hφ.isEmbeddingFamily.arcs '' arcClasses (h.seams b) ⊆
      constantArcs _ ∪ arcClasses (h'.seams b)) :
    ∃ f : Fin γ.numOpen → Fin γ'.numOpen, Injective f ∧
      (∀ s, hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) = .mk (h'.seams b (f s)).arc) ∧
      ∀ s o, B.next (.inl o) = .inr s ↔ B'.next (.inl o) = .inr (f s) := by
  choose f hf hfo using hBD.exists_mk_eq h hβ b hBD' h' hφ hA
  refine ⟨f, fun s u hsu => ?_, hf, hfo⟩
  rcases hst : B.next (.inr s) with o | t
  · have h1 : B.next (.inl o) = .inr s := by rw [← hst, hBD.next_next]
    have h2 := (hfo u o).2 (hsu ▸ (hfo s o).1 h1)
    exact Sum.inr_injective (h1.symm.trans h2)
  · refine (hBD.eq_of_mk_eq h hβ b hst (injective_mapArcs
      (hφ.isEmbeddingFamily.isLocalDiffeomorph_apply b) (hφ.injective b)
        ((hφ.surjective b).range_eq ▸ isClosed_univ) ?_)).symm
    rw [hφ.isEmbeddingFamily.mapArcs_eq_arcs b, hf, hf, hsu]

variable {f : Fin γ.numOpen → Fin γ'.numOpen}
  (hf : ∀ s, hφ.isEmbeddingFamily.arcs (.mk (h.seams b s).arc) = .mk (h'.seams b (f s)).arc)

include hf

omit hBD hβ hBD' in
/-- Seams of one component have the classes of seams of one component. -/
theorem mem_connectedComponent_of_mk_eq {s t : Fin γ.numOpen}
    (hst : (h.seams b t).toFun (middlePoint 0) ∈
      connectedComponent ((h.seams b s).toFun (middlePoint 0))) :
    (h'.seams b (f t)).toFun (middlePoint 0) ∈
      connectedComponent ((h'.seams b (f s)).toFun (middlePoint 0)) := by
  have h1 : ∀ s, φ b ((h.seams b s).toFun (middlePoint 0)) ∈
      connectedComponent ((h'.seams b (f s)).toFun (middlePoint 0)) := fun s => by
    have h2 := hf s
    rw [← hφ.isEmbeddingFamily.mapArcs_eq_arcs b] at h2
    exact pathComponent_subset_component _ (ArcClass.joinedIn_of_mk_eq_mk h2).symm.joined
  have h3 := (hφ.isEmbeddingFamily.isOpenEmbedding b).continuous.mapsTo_connectedComponent _ hst
  rw [connectedComponent_eq (h1 s), connectedComponent_eq h3, ← connectedComponent_eq (h1 t)]
  exact mem_connectedComponent

omit hBD in
/-- Discs with at least three seams correspond to such discs. -/
theorem next_next_ne_of_mk_eq (hfi : Injective f) {s : Fin γ.numOpen}
    (hs : D.next (D.next (.inl s)) ≠ .inl s) : D'.next (D'.next (.inl (f s))) ≠ .inl (f s) := by
  intro hs'
  have hn : ∀ s, ∃ t, D.next (.inl s) = .inl t := fun s => by
    rcases D.next (.inl s) with v | v
    exacts [⟨v, rfl⟩, (Fin.cast hβ v).elim0]
  obtain ⟨t, ht⟩ := hn s
  obtain ⟨u, hu⟩ := hn t
  have h1 := seams_mem_connectedComponent h b ht
  have h2 := (connectedComponent_eq h1).ge (seams_mem_connectedComponent h b hu)
  rcases hBD'.eq_or_next_eq h' b hs' (mem_connectedComponent_of_mk_eq h b h' hφ hf h1) with h3 | h3
  · rw [hfi h3] at ht
    exact hs (by rw [ht, ht])
  rcases hBD'.eq_or_next_eq h' b hs' (mem_connectedComponent_of_mk_eq h b h' hφ hf h2) with h4 | h4
  · rw [hfi h4] at hu
    exact hs (by rw [ht, hu])
  · rw [← hfi (Sum.inl_injective (h3.symm.trans h4)), ← ht] at hu
    rw [D.next.injective hu] at ht
    exact hs (by rw [D.next.injective hu, D.next.injective hu])

/-- Seams that follow each other correspond to such seams. -/
theorem next_eq_of_bijective (hA : arcClasses (h'.seams b) ⊆ hφ.isEmbeddingFamily.arcs ''
      (constantArcs _ ∪ arcClasses (h.seams b))) (hfb : Bijective f) {s t : Fin γ.numOpen}
    (hst : D.next (.inl s) = .inl t) : D'.next (.inl (f s)) = .inl (f t) := by
  by_cases hs : D.next (D.next (.inl s)) = .inl s
  · obtain ⟨ψ, hψ, hψφ, -⟩ := hφ.exists_symm
    let e := Equiv.ofBijective f hfb
    have he : ∀ s, e.symm (f s) = s := e.symm_apply_apply
    have hg : ∀ s', hψ.isEmbeddingFamily.arcs (.mk (h'.seams b s').arc) =
        .mk (h.seams b (e.symm s')).arc := fun s' => by
      obtain ⟨s, rfl⟩ := hfb.2 s'
      rw [← hf, he, ← hφ.isEmbeddingFamily.arcs_comp hψ.isEmbeddingFamily
        (IsSmoothIso.refl Z).isEmbeddingFamily fun b x => (hψφ b x).symm]
      exact (IsSmoothIso.refl Z).isEmbeddingFamily.arcs_eq_self (fun _ _ => rfl) _
    have hs' : D'.next (D'.next (.inl (f s))) = .inl (f s) := by
      by_contra h1
      exact next_next_ne_of_mk_eq h' hβ b hBD h hψ hg e.symm.injective h1 (by rwa [he])
    refine (hBD'.eq_or_next_eq h' b hs' (mem_connectedComponent_of_mk_eq h b h' hφ hf
      (seams_mem_connectedComponent h b hst))).elim (fun h1 => ?_) id
    obtain rfl := hfb.1 h1
    rcases hv : D'.next (.inl (f t)) with v | v
    · have h2 := mem_connectedComponent_of_mk_eq h' b h hψ hg (seams_mem_connectedComponent h' b hv)
      rw [he] at h2
      rcases hBD.eq_or_next_eq h b hs h2 with h3 | h3
      · rw [← h3]
        exact congrArg _ (e.apply_symm_apply v).symm
      · rw [Sum.inl_injective (hst.symm.trans h3)]
        exact congrArg _ (e.apply_symm_apply v).symm
    · exact (Fin.cast hβ v).elim0
  · exact hBD.next_eq_of_mk_eq h hβ b hBD' h' hφ hA hs
      (next_next_ne_of_mk_eq h hβ b hBD' h' hφ hf hfb.1 hs) (hf s) (hf t) hst

omit hBD hβ hBD' in
/-- Corresponding seams have the same branes. -/
theorem src_eq_and_tgt_eq (s : Fin γ.numOpen) :
    γ'.src (f s) = γ.src s ∧ γ'.tgt (f s) = γ.tgt s := by
  have h1 := hf s
  rw [← hφ.isEmbeddingFamily.mapArcs_eq_arcs b] at h1
  rw [← (h'.label_seams b (f s)).1, ← (h'.label_seams b (f s)).2, ← (h.label_seams b s).1,
    ← (h.label_seams b s).2]
  have h2 := ArcClass.joinedIn_of_mk_eq_mk h1
  have h3 := ArcClass.joinedIn_one_of_mk_eq_mk h1
  exact ⟨(label_eq_of_joinedIn (x := ⟨_, h3.target_mem⟩) (y := ⟨_, h3.source_mem⟩) h3.symm).trans
      (hφ.isSmoothEmbedding.label b _ _ rfl),
    (label_eq_of_joinedIn (x := ⟨_, h2.target_mem⟩) (y := ⟨_, h2.source_mem⟩) h2.symm).trans
      (hφ.isSmoothEmbedding.label b _ _ rfl)⟩

end Match

omit hBD hβ in
/-- **Reading strips and discs**: a surface is cut into strips and discs in one way only along the
arcs of a filling system. -/
theorem exists_boundaryIso {B' : SurfaceFamily α γ' 0} {D' : SurfaceFamily γ' β 0}
    {Z' : SurfaceFamily α β 0} {i' j'} (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j)
    (hBD' : AreStripsDiscs B' D') (h' : IsComposite B' D' Z' i' j') (hβ : β.numOpen = 0)
    (hγ : γ.numClosed = 0) (hγ' : γ'.numClosed = 0) {φ} (hφ : IsSmoothIso Z Z' φ)
    (b : ExtendedSimplex 0)
    (hA : hφ.isEmbeddingFamily.arcs '' (constantArcs _ ∪
        h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b)) =
      constantArcs _ ∪ h'.right.isEmbeddingFamily.arcs '' arcClasses (D'.collarStrip b)) :
    ∃ f : BoundaryIso γ γ', (∀ s t, B.next (.inr s) = .inr t →
          B'.next (.inr (f.intervals s)) = .inr (f.intervals t)) ∧
      (∀ o s, B.next (.inl o) = .inr s → B'.next (.inl o) = .inr (f.intervals s)) ∧
      (∀ s t, D.next (.inl s) = .inl t →
        D'.next (.inl (f.intervals s)) = .inl (f.intervals t)) ∧
      ∀ s, hφ.isEmbeddingFamily.arcs (h.right.isEmbeddingFamily.arcs
          (.mk (D.collarStrip b (.inl s)).arc)) =
        h'.right.isEmbeddingFamily.arcs (.mk (D'.collarStrip b (.inl (f.intervals s))).arc) := by
  rw [h.arcs_arcClasses_collarStrip b hβ, h'.arcs_arcClasses_collarStrip b hβ] at hA
  obtain ⟨ψ, hψ, hψφ, -⟩ := hφ.exists_symm
  have hid : ∀ A, hψ.isEmbeddingFamily.arcs (hφ.isEmbeddingFamily.arcs A) = A := fun A => by
    rw [← hφ.isEmbeddingFamily.arcs_comp hψ.isEmbeddingFamily
      (IsSmoothIso.refl Z).isEmbeddingFamily fun b x => (hψφ b x).symm]
    exact (IsSmoothIso.refl Z).isEmbeddingFamily.arcs_eq_self (fun _ _ => rfl) _
  have hA' : arcClasses (h'.seams b) ⊆ hφ.isEmbeddingFamily.arcs ''
    (constantArcs _ ∪ arcClasses (h.seams b)) := hA ▸ subset_union_right
  obtain ⟨f, hfi, hf, hfo⟩ := hBD.exists_injective h hβ b hBD' h' hφ
    ((image_mono subset_union_right).trans hA.le)
  obtain ⟨g, hgi, -⟩ := hBD'.exists_injective h' hβ b hBD h hψ (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨A, hA, rfl⟩ := hA' hA
    rwa [hid])
  obtain ⟨e, rfl⟩ : ∃ e : Fin γ.numOpen ≃ Fin γ'.numOpen, e = f :=
    ⟨.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfi,
      (Fintype.card_le_of_injective f hfi).antisymm (Fintype.card_le_of_injective g hgi)⟩), rfl⟩
  refine ⟨⟨finCongr (hγ.trans hγ'.symm), e, fun s => (src_eq_and_tgt_eq h b h' hφ hf s).1,
    fun s => (src_eq_and_tgt_eq h b h' hφ hf s).2⟩, fun s t hst => ?_, fun o s => (hfo s o).1,
    fun s t => hBD.next_eq_of_bijective h hβ b hBD' h' hφ hf hA' e.bijective, fun s => ?_⟩
  · show B'.next (.inr (e s)) = .inr (e t)
    have h1 : B.next (.inr t) = .inr s := by rw [← hst, hBD.next_next]
    rcases ht : B'.next (.inr (e s)) with o | t'
    · have h2 := (hfo s o).2 (by rw [← ht, hBD'.next_next])
      rw [← h2, hBD.next_next] at hst
      exact (Sum.inl_ne_inr hst).elim
    · have h2 : B'.next (.inr t') = .inr (e s) := by rw [← ht, hBD'.next_next]
      refine congrArg _ (hBD'.eq_of_mk_eq h' hβ b h2 ?_).symm
      rw [h'.mk_arc_seams_eq_reverse b (fun x => (hBD'.left x).1) ht h2, ← hf, ← hf,
        h.mk_arc_seams_eq_reverse b (fun x => (hBD.left x).1) hst h1,
        ← hφ.isEmbeddingFamily.mapArcs_eq_arcs b]
      exact (ArcClass.map_reverse _ _ _).symm
  · rw [← h.right.isEmbeddingFamily.mapArcs_eq_arcs b,
      ← h'.right.isEmbeddingFamily.mapArcs_eq_arcs b]
    exact hf s

end SurfaceFamily.AreStripsDiscs

end StatementNotions.OpenModuli
