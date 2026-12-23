/-
The filling systems of unions of discs, and the arcs of strips in a glued surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FewEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.PieceArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Exceptional

/-!
# The arcs of strips in a glued surface

In a union of strips, discs with two open boundaries, all arcs belong to the least filling system.
If strips are glued to another surface, their arcs are those of its open boundaries.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isFilling_leastArcs_of_components`
* `StatementNotions.OpenModuli.SurfaceFamily.leastArcs_eq_univ_of_next_next`: strips.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.isCutSystem_seams`: the seams cut a surface
  into its pieces.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite.range_arcs_union_eq`: the arcs of strips.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- Embeddings respect the reversal of arcs. -/
theorem IsEmbeddingFamily.arcs_reverse {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] {n : ℕ} {φ : ExtendedSimplex n → M → N}
    (hφ : IsEmbeddingFamily φ) (c : ArcClass ((𝓡∂ 2).boundary M)) :
    hφ.arcs c.reverse = (hφ.arcs c).reverse := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  rfl

section Reverse

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {κ : ι → Strip S} {c : ArcClass ((𝓡∂ 2).boundary S)}

/-- The reverse of a constant arc is constant. -/
theorem reverse_mem_constantArcs (hc : c ∈ constantArcs ((𝓡∂ 2).boundary S)) :
    c.reverse ∈ constantArcs ((𝓡∂ 2).boundary S) := by
  obtain ⟨x, rfl⟩ := hc
  exact ⟨x, rfl⟩

/-- The classes of the arcs of a family of strips lie in a set that contains the reverse of its
elements if this is so in one direction. -/
theorem arcClasses_subset {A : Set (ArcClass ((𝓡∂ 2).boundary S))} (hA : ∀ c ∈ A, c.reverse ∈ A)
    (h : ∀ i, .mk (κ i).arc ∈ A) : arcClasses κ ⊆ A :=
  iUnion_subset fun i => pair_subset (h i) (hA _ (h i))

end Reverse

namespace SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}

/-- Filling systems contain the reverse of their arcs. -/
theorem IsFilling.reverse_mem {X : SurfaceFamily α β n}
    {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A)
    {c : ArcClass ((𝓡∂ 2).boundary X.carrier)} (hc : c ∈ A) : c.reverse ∈ A := by
  obtain ⟨m, κ, -, rfl⟩ := hA ((ExtendedSimplex.chart n).symm 0)
  exact hc.imp (.imp reverse_mem_constantArcs reverse_mem_arcClasses) reverse_mem_arcClasses

/-- If the components of a surface are simply connected, the least filling system is one. -/
theorem isFilling_leastArcs_of_components {X : SurfaceFamily α β n}
    (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)) :
    X.IsFilling X.leastArcs := by
  intro b
  refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun x _ => ?_⟩, ?_⟩
  · rw [iUnion_of_empty, compl_empty, connectedComponentIn_univ]
    exact hX x
  · rw [leastArcs_eq b]
    simp [arcClasses]

/-- In a union of discs with two open boundaries all arcs belong to the least filling system. -/
theorem leastArcs_eq_univ_of_next_next {X : SurfaceFamily α β n}
    (hX : ∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x) ∧ (X.endsAt x).Nonempty)
    (h2 : ∀ e, X.next (X.next e) = e) : X.leastArcs = univ := by
  refine eq_univ_of_forall fun c => ?_
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨e, he⟩ := (hX (a.1 0)).2
  have he := (mem_endsAt_iff b (middlePoint 0)).1 he
  have ha : a.1 1 ∈ connectedComponent (a.1 0) :=
    (isPreconnected_range a.1.continuous).subset_connectedComponent (mem_range_self 0)
      (mem_range_self 1)
  obtain ⟨k, hk, hk0⟩ := exists_side_eq_mk (x := ⟨a.1 0, a.2.1⟩) (hX _).1 he
  obtain ⟨k', hk', hk1⟩ := exists_side_eq_mk (x := ⟨a.1 1, a.2.2⟩) (hX _).1
    (connectedComponent_eq ha ▸ he)
  obtain ⟨m, rfl⟩ := hk.symm.trans hk'
  rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (h2 k) m with hm | hm
  · rw [hm] at hk1
    exact mk_mem_leastArcs_of_components (fun x => (hX x).1) hk0.symm hk1.symm
  · rw [hm] at hk1
    exact mk_mem_leastArcs_of_components (fun x => (hX x).1)
      (hk0.symm.trans (side_next k).symm) hk1.symm

namespace IsComposite

variable {B : SurfaceFamily α γ n} {D : SurfaceFamily γ β n} {Z : SurfaceFamily α β n}
  {i : ExtendedSimplex n → B.carrier → Z.carrier} {j : ExtendedSimplex n → D.carrier → Z.carrier}
  {b : ExtendedSimplex n} (h : IsComposite B D Z i j)

/-- The arcs of the incoming boundaries of the surface. -/
theorem arcs_left_inl (o : Fin α.numOpen) :
    h.left.isEmbeddingFamily.arcs (.mk (B.collarStrip b (.inl o)).arc) =
      .mk (Z.collarStrip b (.inl o)).arc := by
  rw [← h.left.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arc _ (h.left.injective b)]
  exact congrArg (fun κ : Strip Z.carrier => ZerothHomotopy.mk κ.arc)
    (Strip.ext (funext fun z => (h.incoming o b z).symm))

/-- The arcs of the outgoing boundaries of the surface. -/
theorem arcs_right_inr (o : Fin β.numOpen) :
    h.right.isEmbeddingFamily.arcs (.mk (D.collarStrip b (.inr o)).arc) =
      .mk (Z.collarStrip b (.inr o)).arc := by
  rw [← h.right.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arc _ (h.right.injective b)]
  exact congrArg (fun κ : Strip Z.carrier => ZerothHomotopy.mk κ.arc)
    (Strip.ext (funext fun z => (h.outgoing o b z).symm))

/-- The arcs of the seams as arcs of the first piece. -/
theorem arcs_left_inr (s : Fin γ.numOpen) :
    h.left.isEmbeddingFamily.arcs (.mk (B.collarStrip b (.inr s)).arc) =
      .mk (h.seams b s).arc := by
  rw [← h.left.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arc _ (h.left.injective b), h.seams_eq]

/-- The arcs of the seams as arcs of the second piece. -/
theorem arcs_right_inl (s : Fin γ.numOpen) :
    h.right.isEmbeddingFamily.arcs (.mk (D.collarStrip b (.inl s)).arc) =
      .mk (h.seams b s).arc := by
  rw [← h.right.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arc _ (h.right.injective b)]
  rfl

/-- Every constant arc lies in one of the pieces. -/
theorem constantArcs_eq : constantArcs ((𝓡∂ 2).boundary Z.carrier) =
    h.left.isEmbeddingFamily.arcs '' constantArcs _ ∪
      h.right.isEmbeddingFamily.arcs '' constantArcs _ := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  exact constantArcs_union (h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b)
    (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (eq_univ_of_forall (h.mem_range b))

include h

/-- The seams cut a surface into its pieces. -/
theorem isCutSystem_seams (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x))
    (hD : ∀ y : D.carrier, SimplyConnectedSpace (connectedComponent y)) (b : ExtendedSimplex n) :
    IsCutSystem (h.seams b) := by
  obtain ⟨f, hf, g, hg, hfi, hgi, hd, hr, -⟩ := h.exists_disjoint_pieces b
  have hfe := isOpenEmbedding_of_isLocalDiffeomorph hf hfi
  have hge := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  refine ⟨fun s t hst => ?_, fun z hz => ?_⟩
  · beta_reduce
    rw [Strip.range_arc, Strip.range_arc, disjoint_left]
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
    exact hst (congrArg Prod.fst (h.injective_seams b (a₁ := (t, w)) (a₂ := (s, z)) hw)).symm
  · rw [hr, mem_compl_iff, not_not] at hz
    rw [hr, compl_compl]
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [← image_univ, connectedComponentIn_image_union hfe isOpen_univ hge.isOpen_range
        (by rwa [image_univ]) (mem_univ x), connectedComponentIn_univ]
      have := hB x
      exact (hfe.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace
    · rw [union_comm, ← image_univ, connectedComponentIn_image_union hge isOpen_univ
        hfe.isOpen_range (by rwa [image_univ, disjoint_comm]) (mem_univ y),
        connectedComponentIn_univ]
      have := hD y
      exact (hge.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The least filling system that contains the arcs of the strips. -/
theorem range_arcs_union_eq
    (hB : ∀ x : B.carrier, SimplyConnectedSpace (connectedComponent x) ∧ (B.endsAt x).Nonempty)
    (h2 : ∀ e, B.next (B.next e) = e) (hr : ∀ o, (B.next (.inl o)).isRight)
    (b : ExtendedSimplex n) :
    range h.left.isEmbeddingFamily.arcs ∪ h.right.isEmbeddingFamily.arcs '' D.leastArcs =
      constantArcs _ ∪ h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b) := by
  rw [← image_univ, ← leastArcs_eq_univ_of_next_next hB h2, leastArcs_eq b, leastArcs_eq b,
    image_union, image_union, union_union_union_comm, ← h.constantArcs_eq,
    ← h.left.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arcClasses _ (h.left.injective b),
    ← h.right.isEmbeddingFamily.mapArcs_eq_arcs b, mapArcs_arcClasses _ (h.right.injective b)]
  refine congrArg _ (union_eq_right.2 (arcClasses_subset (fun _ => reverse_mem_arcClasses) ?_))
  have hseam : ∀ s, (.mk (h.seams b s).arc : ArcClass ((𝓡∂ 2).boundary Z.carrier)) ∈ arcClasses
      (Strip.map (h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b) (h.right.injective b) ∘
        D.collarStrip b) := fun s => mem_iUnion.2 ⟨.inl s, .inl rfl⟩
  rintro (o | s)
  · obtain ⟨s, hs⟩ := Sum.isRight_iff.1 (hr o)
    have h3 := h.mk_arc_seams_eq b (fun x => (hB x).1) hs (hs ▸ h2 _)
    rw [← h.arcs_left_inl, ← h.left.isEmbeddingFamily.mapArcs_eq_arcs b,
      mapArcs_arc _ (h.left.injective b)] at h3
    exact h3 ▸ hseam s
  · rw [comp_apply, ← h.seams_eq]
    exact hseam s

end IsComposite

end SurfaceFamily

end StatementNotions.OpenModuli
