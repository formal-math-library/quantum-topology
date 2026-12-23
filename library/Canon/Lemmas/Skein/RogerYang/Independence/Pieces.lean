/-
Discs and annuli cut out of a connected punctured surface by one system of curves.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Basic

/-!
# Pieces bounded by a system of curves

Let `X` be a connected space, `V` a nonempty set of its points, the punctures, and `D` a subset,
the curves.  A system of pieces consists of open connected sets with pairwise disjoint closures
whose frontiers together make up `D`: some of them, the annuli, have no puncture in the closure,
and their frontiers are two-sided; each of the others, the discs, holds a puncture.

Each piece is a component of the complement of `D`.  So two systems of pieces with the same
curves and the same punctures in their discs have the same discs, those being the components that
hold the punctures concerned.  They have the same annuli as well: otherwise annuli of the two
systems alternate along the curves and fill up a set that is open, closed and free of punctures.

## Main definitions

* `Skein.RogerYang.ArcDetermined.IsPieces V D P Q`: annuli `P` and discs `Q` with curves `D`.

## Main statements

* `Skein.RogerYang.ArcDetermined.IsPieces.exists_equiv`: two systems have the same pieces.
-/

open Set Topology

namespace Skein.RogerYang.ArcDetermined

variable {X : Type*} [TopologicalSpace X] {V D : Set X} {p q p' q' : ℕ}
  {P : Fin p → Set X} {Q : Fin q → Set X} {P' : Fin p' → Set X} {Q' : Fin q' → Set X}

/-- The open set `R` is preconnected and bounded by a part of `D`, which it does not meet. -/
structure IsRegion (D R : Set X) : Prop where
  isOpen : IsOpen R
  isPreconnected : IsPreconnected R
  frontier_subset : frontier R ⊆ D
  disjoint : Disjoint R D

/-- A preconnected set that misses `D` and meets a region lies in it. -/
theorem IsRegion.subset_of_inter {R Y : Set X} (h : IsRegion D R) (hY : IsPreconnected Y)
    (hd : Disjoint Y D) (hne : (Y ∩ R).Nonempty) : Y ⊆ R := by
  refine hY.subset_left_of_subset_union h.isOpen isClosed_closure.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx)) (fun x hx => ?_) hne
  by_cases hc : x ∈ closure R
  · refine Or.inl (by_contra fun hR => disjoint_left.1 hd hx (h.frontier_subset ?_))
    rw [h.isOpen.frontier_eq]
    exact ⟨hc, hR⟩
  · exact Or.inr hc

/-- Regions that meet are equal. -/
theorem IsRegion.eq_of_inter {R R' : Set X} (h : IsRegion D R) (h' : IsRegion D R')
    (hne : (R ∩ R').Nonempty) : R = R' :=
  (h'.subset_of_inter h.isPreconnected h.disjoint hne).antisymm
    (h.subset_of_inter h'.isPreconnected h'.disjoint (inter_comm R R' ▸ hne))

/-- Open connected sets with pairwise disjoint closures whose frontiers make up `D`: the `P i`
have no puncture in the closure and have on the far side of every frontier point one connected set
off `D`, the `Q j` hold punctures. -/
structure IsPieces (V D : Set X) (P : Fin p → Set X) (Q : Fin q → Set X) : Prop where
  isOpen : ∀ k : Fin p ⊕ Fin q, IsOpen (Sum.elim P Q k)
  isConnected : ∀ k : Fin p ⊕ Fin q, IsConnected (Sum.elim P Q k)
  pairwise : Pairwise fun k l : Fin p ⊕ Fin q =>
    Disjoint (closure (Sum.elim P Q k)) (closure (Sum.elim P Q l))
  iUnion_frontier : (⋃ k : Fin p ⊕ Fin q, frontier (Sum.elim P Q k)) = D
  disjoint_V : ∀ i, Disjoint (closure (P i)) V
  inter_V : ∀ j, (Q j ∩ V).Nonempty
  side : ∀ i, ∀ x ∈ frontier (P i), ∃ N ∈ 𝓝 x, ∃ Y, IsPreconnected Y ∧ Disjoint Y D ∧
    N ⊆ closure (P i) ∪ Y

namespace IsPieces

theorem isRegion (h : IsPieces V D P Q) (k : Fin p ⊕ Fin q) : IsRegion D (Sum.elim P Q k) := by
  refine ⟨h.isOpen k, (h.isConnected k).isPreconnected,
    h.iUnion_frontier ▸ subset_iUnion (fun k => frontier (Sum.elim P Q k)) k, ?_⟩
  rw [← h.iUnion_frontier]
  simp only [disjoint_iUnion_right]
  intro l
  rcases eq_or_ne k l with rfl | hkl
  · rw [(h.isOpen k).frontier_eq]
    exact disjoint_sdiff_right
  · exact ((h.pairwise hkl).mono subset_closure frontier_subset_closure)

/-- A system of pieces carried by a homeomorphism which keeps the punctures. -/
theorem image {Z : Type*} [TopologicalSpace Z] {V' : Set Z} (h : IsPieces V D P Q) (f : X ≃ₜ Z)
    (hV : f '' V = V') :
    IsPieces V' (f '' D) (fun i => f '' P i) (fun j => f '' Q j) := by
  have he : ∀ k : Fin p ⊕ Fin q, Sum.elim (fun i => f '' P i) (fun j => f '' Q j) k =
      f '' Sum.elim P Q k := fun k => by cases k <;> rfl
  refine ⟨fun k => ?_, fun k => ?_, fun k l hkl => ?_, ?_, fun i => ?_, fun j => ?_,
    fun i x hx => ?_⟩
  · rw [he, f.isOpen_image]
    exact h.isOpen k
  · rw [he]
    exact (h.isConnected k).image _ f.continuous.continuousOn
  · simp only [he, ← f.image_closure]
    exact (disjoint_image_iff f.injective).2 (h.pairwise hkl)
  · simp only [he, ← f.image_frontier, ← image_iUnion, h.iUnion_frontier]
  · rw [← f.image_closure, ← hV]
    exact (disjoint_image_iff f.injective).2 (h.disjoint_V i)
  · rw [← hV, ← image_inter f.injective]
    exact (h.inter_V j).image _
  · rw [← f.image_frontier] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨N, hN, Y, hY, hYD, hNY⟩ := h.side i x hx
    refine ⟨f '' N, f.isOpenMap.image_mem_nhds hN, f '' Y,
      hY.image _ f.continuous.continuousOn, (disjoint_image_iff f.injective).2 hYD, ?_⟩
    rw [← f.image_closure, ← image_union]
    exact image_mono hNY

/-- Annuli are told apart by their sets. -/
theorem eq_of_annulus_eq (h : IsPieces V D P Q) {i k : Fin p} (he : P i = P k) : i = k := by
  by_contra hne
  have hd := h.pairwise (show (Sum.inl i : Fin p ⊕ Fin q) ≠ Sum.inl k by simpa using hne)
  obtain ⟨x, hx⟩ : (P i).Nonempty := (h.isConnected (Sum.inl i)).nonempty
  exact disjoint_left.1 hd (subset_closure hx) (subset_closure (show x ∈ P k from he ▸ hx))

/-- Discs are told apart by their sets. -/
theorem eq_of_disc_eq (h : IsPieces V D P Q) {i k : Fin q} (he : Q i = Q k) : i = k := by
  by_contra hne
  have hd := h.pairwise (show (Sum.inr i : Fin p ⊕ Fin q) ≠ Sum.inr k by simpa using hne)
  obtain ⟨x, hx⟩ : (Q i).Nonempty := (h.isConnected (Sum.inr i)).nonempty
  exact disjoint_left.1 hd (subset_closure hx) (subset_closure (show x ∈ Q k from he ▸ hx))

/-- Every disc of one system is a disc of another with the same punctures in its discs. -/
theorem exists_disc_eq (h : IsPieces V D P Q) (h' : IsPieces V D P' Q')
    (hE : V ∩ ⋃ j, Q j ⊆ ⋃ j, Q' j) (j : Fin q) : ∃ l, Q j = Q' l := by
  obtain ⟨v, hvQ, hvV⟩ := h.inter_V j
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hE ⟨hvV, mem_iUnion.2 ⟨j, hvQ⟩⟩)
  exact ⟨l, (h.isRegion (Sum.inr j)).eq_of_inter (h'.isRegion (Sum.inr l)) ⟨v, hvQ, hl⟩⟩

/-- At a frontier point of an annulus of the first system that is not one of the second, the
annulus of the second on the far side is none of the first, and the two fill a neighbourhood. -/
theorem exists_next (h : IsPieces V D P Q) (h' : IsPieces V D P' Q')
    (hQ : ∀ l, ∃ j, Q j = Q' l) {i : Fin p} (hi : ∀ k, P i ≠ P' k) {x : X}
    (hx : x ∈ frontier (P i)) :
    ∃ k, x ∈ frontier (P' k) ∧ (∀ l, P' k ≠ P l) ∧
      ∃ N ∈ 𝓝 x, N ⊆ closure (P' k) ∪ closure (P i) := by
  have hxD : x ∈ D := (h.isRegion (Sum.inl i)).frontier_subset hx
  rw [← h'.iUnion_frontier, mem_iUnion] at hxD
  obtain ⟨k | l, hk⟩ := hxD
  · refine ⟨k, hk, fun l hl => ?_, ?_⟩
    · rcases eq_or_ne l i with rfl | hli
      · exact hi k hl.symm
      · exact disjoint_left.1 (h.pairwise (show (Sum.inl l : Fin p ⊕ Fin q) ≠ Sum.inl i by
          simpa using hli)) (frontier_subset_closure (show x ∈ frontier (P l) from hl ▸ hk))
          (frontier_subset_closure hx)
    obtain ⟨N, hN, Y, hY, hYD, hNY⟩ := h'.side k x hk
    refine ⟨N, hN, hNY.trans (union_subset_union_right _ ?_)⟩
    obtain ⟨y, hyN, hyP⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hx) N hN
    have hyY : y ∈ Y := (hNY hyN).resolve_left fun hy => by
      rw [closure_eq_self_union_frontier] at hy
      rcases hy with hy | hy
      · exact hi k ((h.isRegion (Sum.inl i)).eq_of_inter (h'.isRegion (Sum.inl k)) ⟨y, hyP, hy⟩)
      · exact disjoint_left.1 (h.isRegion (Sum.inl i)).disjoint hyP
          ((h'.isRegion (Sum.inl k)).frontier_subset hy)
    exact ((h.isRegion (Sum.inl i)).subset_of_inter hY hYD ⟨y, hyY, hyP⟩).trans subset_closure
  · obtain ⟨j, hj⟩ := hQ l
    have hk' : x ∈ frontier (Q j) := hj ▸ hk
    exact absurd (frontier_subset_closure hk') (disjoint_left.1 (h.pairwise
      (show (Sum.inl i : Fin p ⊕ Fin q) ≠ Sum.inr j by simp)) (frontier_subset_closure hx))

/-- Every annulus of one system is an annulus of another with the same discs. -/
theorem exists_annulus_eq [PreconnectedSpace X] (hne : V.Nonempty) (h : IsPieces V D P Q)
    (h' : IsPieces V D P' Q') (hQ : ∀ l, ∃ j, Q j = Q' l) (hQ' : ∀ j, ∃ l, Q' l = Q j)
    (i : Fin p) : ∃ k, P i = P' k := by
  by_contra hi
  push Not at hi
  let K : Set X := (⋃ (i) (_ : ∀ k, P i ≠ P' k), closure (P i)) ∪
    ⋃ (k) (_ : ∀ i, P' k ≠ P i), closure (P' k)
  have hcl : IsClosed K := (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite
    fun _ => isClosed_closure).union
      (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hop : IsOpen K := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x (hx | hx)
    · obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
      have hsub : closure (P l) ⊆ K := fun y hy => Or.inl (mem_iUnion₂.2 ⟨l, hl, hy⟩)
      rw [closure_eq_self_union_frontier] at hx
      rcases hx with hx | hx
      · exact Filter.mem_of_superset ((h.isOpen (Sum.inl l)).mem_nhds hx)
          (subset_closure.trans hsub)
      · obtain ⟨k, -, hk, N, hN, hNs⟩ := h.exists_next h' hQ hl hx
        exact Filter.mem_of_superset hN (hNs.trans
          (union_subset (fun y hy => Or.inr (mem_iUnion₂.2 ⟨k, hk, hy⟩)) hsub))
    · obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
      have hsub : closure (P' l) ⊆ K := fun y hy => Or.inr (mem_iUnion₂.2 ⟨l, hl, hy⟩)
      rw [closure_eq_self_union_frontier] at hx
      rcases hx with hx | hx
      · exact Filter.mem_of_superset ((h'.isOpen (Sum.inl l)).mem_nhds hx)
          (subset_closure.trans hsub)
      · obtain ⟨k, -, hk, N, hN, hNs⟩ := h'.exists_next h hQ' hl hx
        exact Filter.mem_of_superset hN (hNs.trans
          (union_subset (fun y hy => Or.inl (mem_iUnion₂.2 ⟨k, hk, hy⟩)) hsub))
  obtain ⟨x, hx⟩ : (P i).Nonempty := (h.isConnected (Sum.inl i)).nonempty
  have huniv : K = univ := IsClopen.eq_univ ⟨hcl, hop⟩
    ⟨x, Or.inl (mem_iUnion₂.2 ⟨i, hi, subset_closure hx⟩)⟩
  obtain ⟨v, hv⟩ := hne
  rcases huniv.ge (mem_univ v) with hv' | hv'
  · obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hv'
    exact disjoint_left.1 (h.disjoint_V l) hl hv
  · obtain ⟨l, -, hl⟩ := mem_iUnion₂.1 hv'
    exact disjoint_left.1 (h'.disjoint_V l) hl hv

/-- **Two systems of pieces with the same curves and the same punctures in their discs have the
same pieces.** -/
theorem exists_equiv [PreconnectedSpace X] (hne : V.Nonempty) (h : IsPieces V D P Q)
    (h' : IsPieces V D P' Q') (hE : V ∩ ⋃ j, Q j = V ∩ ⋃ j, Q' j) :
    ∃ (σ : Fin p ≃ Fin p') (τ : Fin q ≃ Fin q'),
      (∀ i, P i = P' (σ i)) ∧ ∀ j, Q j = Q' (τ j) := by
  have hQ : ∀ j, ∃ l, Q j = Q' l := h.exists_disc_eq h' (hE ▸ inter_subset_right)
  have hQ' : ∀ l, ∃ j, Q' l = Q j := h'.exists_disc_eq h (hE.symm ▸ inter_subset_right)
  have hQs : ∀ l, ∃ j, Q j = Q' l := fun l => (hQ' l).imp fun _ => Eq.symm
  have hQs' : ∀ j, ∃ l, Q' l = Q j := fun j => (hQ j).imp fun _ => Eq.symm
  choose s hs using h.exists_annulus_eq hne h' hQs hQs'
  choose t ht using hQ
  refine ⟨Equiv.ofBijective s ⟨fun a b e => h.eq_of_annulus_eq (by rw [hs, hs, e]), fun k => ?_⟩,
    Equiv.ofBijective t ⟨fun a b e => h.eq_of_disc_eq (by rw [ht, ht, e]), fun l => ?_⟩, hs, ht⟩
  · obtain ⟨i, hi⟩ := h'.exists_annulus_eq hne h hQs' hQs k
    exact ⟨i, h'.eq_of_annulus_eq (by rw [← hs, hi])⟩
  · obtain ⟨j, hj⟩ := hQ' l
    exact ⟨j, h'.eq_of_disc_eq (by rw [← ht, hj])⟩

end IsPieces

end Skein.RogerYang.ArcDetermined
