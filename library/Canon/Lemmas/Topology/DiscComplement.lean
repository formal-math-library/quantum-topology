/-
The complement of a union of open sets with connected boundaries is connected.
-/
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Complements of unions of sets with connected boundary

In a connected locally connected space let open connected sets have connected boundaries, none of
which meets the union of the sets. Then what is left when all the sets are removed is connected:
a separation of it sorts the sets by the side of their boundaries, and so extends to a separation
of the space.

## Main results

* `isPreconnected_compl_iUnion_of_frontier`: the statement.
-/

open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U : ι → Set X}

/-- Two of the sets that meet are equal. -/
theorem eq_of_inter_nonempty_of_frontier (hU : ∀ i, IsOpen (U i))
    (hconn : ∀ i, IsPreconnected (U i)) (hsub : ∀ i, frontier (U i) ⊆ (⋃ i, U i)ᶜ) {i j : ι}
    (h : (U i ∩ U j).Nonempty) : U i = U j := by
  have key : ∀ i j, (U i ∩ U j).Nonempty → U j ⊆ U i := fun i j h => by
    refine (hconn j).subset_left_of_subset_union (hU i) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) (inter_comm _ _ ▸ h)
    by_contra hne
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hne
    exact hsub i ((hU i).frontier_eq ▸ ⟨hne.2, hne.1⟩) (mem_iUnion_of_mem j hx)
  exact (key j i (inter_comm _ _ ▸ h)).antisymm (key i j h)

/-- **The complement is connected.** In a connected locally connected space, the complement of a
union of open connected sets with connected boundaries outside the union is connected. -/
theorem isPreconnected_compl_iUnion_of_frontier [PreconnectedSpace X] [LocallyConnectedSpace X]
    (hU : ∀ i, IsOpen (U i)) (hconn : ∀ i, IsPreconnected (U i))
    (hfr : ∀ i, IsPreconnected (frontier (U i)))
    (hsub : ∀ i, frontier (U i) ⊆ (⋃ i, U i)ᶜ) : IsPreconnected (⋃ i, U i)ᶜ := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hne
  have hC : IsClosed (⋃ i, U i)ᶜ := (isOpen_iUnion hU).isClosed_compl
  set C := (⋃ i, U i)ᶜ
  have hdisj : ∀ x ∈ C, x ∈ t → x ∉ t' := fun x hx h h' => hne ⟨x, hx, h, h'⟩
  have hside : ∀ i, frontier (U i) ⊆ t ∨ frontier (U i) ⊆ t' := fun i =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hfr i) t t' ht ht' ((hsub i).trans hcov)
      (eq_empty_of_forall_notMem fun x hx => hdisj x (hsub i hx.1) hx.2.1 hx.2.2)
  -- the part of the space on the side of `t`
  set E := (C ∩ t) ∪ ⋃ i, ⋃ (_ : frontier (U i) ⊆ t), U i
  set F := (C ∩ t') ∪ ⋃ i, ⋃ (_ : frontier (U i) ⊆ t'), U i
  have hclosed : ∀ s, IsClosed s → IsClosed ((C ∩ s) ∪ ⋃ i, ⋃ (_ : frontier (U i) ⊆ s), U i) := by
    intro s hs
    refine isClosed_of_closure_subset fun x hx => ?_
    rw [closure_union, (hC.inter hs).closure_eq] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    by_cases hxC : x ∈ C
    · refine Or.inl ⟨hxC, by_contra fun hxs => ?_⟩
      obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVs⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1
        (hs.isOpen_compl.mem_nhds hxs)
      obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hVo hxV
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      refine absurd (hVc.isPreconnected.subset_left_of_subset_union (hU i)
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun z hz => ?_) ⟨y, hyV, hyi⟩ hxV) (fun h => hxC (mem_iUnion_of_mem i h))
      by_contra hn
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
      exact hVs hz (hi ((hU i).frontier_eq ▸ ⟨hn.2, hn.1⟩))
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 hxC)
      obtain ⟨y, hyj, hy⟩ := mem_closure_iff.1 hx _ (hU j) hj
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
      exact Or.inr (mem_iUnion₂.2 ⟨i, hi,
        (eq_of_inter_nonempty_of_frontier hU hconn hsub ⟨y, hyi, hyj⟩).symm ▸ hj⟩)
  have hcompl : Eᶜ = F := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · by_cases hxC : x ∈ C
      · exact Or.inl ⟨hxC, (hcov hxC).resolve_left fun h => hx (Or.inl ⟨hxC, h⟩)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hxC)
      exact Or.inr (mem_iUnion₂.2
        ⟨i, (hside i).resolve_left fun h => hx (Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩)), hi⟩)
    · rintro (hxF | hxF) (hxE | hxE)
      · exact hdisj x hxF.1 hxE.2 hxF.2
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hxE
        exact hxF.1 (mem_iUnion_of_mem i hi)
      · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hxF
        exact hxE.1 (mem_iUnion_of_mem i hi)
      obtain ⟨i, hit', hi⟩ := mem_iUnion₂.1 hxF
      obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 hxE
      rw [eq_of_inter_nonempty_of_frontier hU hconn hsub ⟨x, hj, hi⟩] at hjt
      have hempty : frontier (U i) = ∅ :=
        eq_empty_of_forall_notMem fun y hy => hdisj y (hsub i hy) (hjt hy) (hit' hy)
      have huniv := (isClopen_iff_frontier_eq_empty.2 hempty).eq_univ ⟨x, hi⟩
      exact ha.1 (mem_iUnion_of_mem i (huniv ▸ mem_univ a))
  have hEclopen : IsClopen E := ⟨hclosed t ht, isClosed_compl_iff.1 (hcompl ▸ hclosed t' ht')⟩
  have := hEclopen.eq_univ ⟨a, Or.inl ha⟩
  have hbF : b ∈ F := Or.inl hb
  rw [← hcompl, this, compl_univ] at hbF
  exact hbF
