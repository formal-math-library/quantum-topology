/-
The theta-curve theorem in planar spaces.
-/
import Canon.Lemmas.PlanarSpace.CurveTheorem

/-!
# The theta-curve theorem in planar spaces

A crosscut of a Jordan curve divides its inside into the insides of the two Jordan curves that it
forms with the two arcs of the curve.

## Main results

* `Jordan.IsPlanar.insideFrom_eq_union_of_crosscut`
-/

open Set Metric Topology

namespace Jordan

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]

/-- **The theta-curve theorem.** Let `J = J₁ ∪ J₂` be a Jordan curve, the union of two arcs from `p`
to `q`, and let `L` be an arc from `p` to `q` that lies inside `J` except for its end points.  Then
`J₁ ∪ L` and `J₂ ∪ L` are Jordan curves with disjoint insides, and the inside of `J` is the union of
these two insides and of `L` without its end points. -/
theorem IsPlanar.insideFrom_eq_union_of_crosscut (hZ : IsPlanar Z) {o : Z} {J J₁ J₂ L : Set Z}
    {p q : Z} (hJ : IsJordanCurve J) (ho : o ∉ J) (h₁ : IsArc J₁ p q) (h₂ : IsArc J₂ p q)
    (hun : J₁ ∪ J₂ = J) (hint : J₁ ∩ J₂ = {p, q}) (hL : IsArc L p q)
    (hLU : L ⊆ insideFrom o J ∪ {p, q}) :
    IsJordanCurve (J₁ ∪ L) ∧ IsJordanCurve (J₂ ∪ L) ∧
      Disjoint (insideFrom o (J₁ ∪ L)) (insideFrom o (J₂ ∪ L)) ∧
      insideFrom o J = insideFrom o (J₁ ∪ L) ∪ insideFrom o (J₂ ∪ L) ∪ (L \ {p, q}) := by
  have hpJ : p ∈ J := hun ▸ Or.inl h₁.left_mem
  have hqJ : q ∈ J := hun ▸ Or.inl h₁.right_mem
  have hpq : ∀ z ∈ ({p, q} : Set Z), z ∈ J := by
    rintro z (rfl | rfl)
    exacts [hpJ, hqJ]
  -- the crosscut meets the curve only in its end points, and misses the base point
  have hLJ : ∀ z ∈ L, z ∈ J → z ∈ ({p, q} : Set Z) := fun z hzL hzJ =>
    (hLU hzL).resolve_left fun h => h (Or.inl hzJ)
  have hoL : o ∉ L := fun h => (hLU h).elim
    (fun h' => h' (Or.inr (mem_connectedComponentIn ho))) fun h' => ho (hpq o h')
  have hLi : ∀ A, IsArc A p q → A ⊆ J → A ∩ L = {p, q} := by
    intro A hA hAJ
    refine Subset.antisymm (fun z hz => hLJ z hz.2 (hAJ hz.1)) ?_
    rintro z (rfl | rfl)
    exacts [⟨hA.left_mem, hL.left_mem⟩, ⟨hA.right_mem, hL.right_mem⟩]
  have hs₁ : J₁ ⊆ J := hun ▸ subset_union_left
  have hs₂ : J₂ ⊆ J := hun ▸ subset_union_right
  have hJC₁ : IsJordanCurve (J₁ ∪ L) := h₁.isJordanCurve_union hL.symm (hLi _ h₁ hs₁)
  have hJC₂ : IsJordanCurve (J₂ ∪ L) := h₂.isJordanCurve_union hL.symm (hLi _ h₂ hs₂)
  have ho₁ : o ∉ J₁ ∪ L := fun h => h.elim (fun h => ho (hs₁ h)) hoL
  have ho₂ : o ∉ J₂ ∪ L := fun h => h.elim (fun h => ho (hs₂ h)) hoL
  -- the outside of `J` and the other arc `B` lie in the outside of `A ∪ L`
  have key : ∀ A B : Set Z, IsArc A p q → A ∪ B = J → A ∩ B = {p, q} → o ∉ A ∪ L →
      insideFrom o (A ∪ L) ⊆ insideFrom o J ∧ Disjoint (insideFrom o (A ∪ L)) B := by
    intro A B hA hAB hABint hoA
    have hW : outsideFrom o J ∪ (B \ {p, q}) ⊆ outsideFrom o (A ∪ L) := by
      refine IsPreconnected.subset_connectedComponentIn ?_ (Or.inl (mem_connectedComponentIn ho)) ?_
      · refine isPreconnected_connectedComponentIn.subset_closure subset_union_left
          (union_subset subset_closure fun z hz => frontier_subset_closure ?_)
        exact (hZ.frontier_outsideFrom hJ ho).symm.subset (hAB ▸ Or.inr hz.1)
      · rintro z (hz | hz) (hzA | hzL)
        · exact connectedComponentIn_subset _ _ hz (hAB ▸ Or.inl hzA)
        · exact (hLU hzL).elim (fun h => h (Or.inr hz)) fun h =>
            connectedComponentIn_subset _ _ hz (hpq z h)
        · exact hz.2 (hABint ▸ ⟨hzA, hz.1⟩)
        · exact hz.2 (hLJ z hzL (hAB ▸ Or.inr hz.1))
    have hB : Disjoint (insideFrom o (A ∪ L)) B := by
      refine disjoint_left.2 fun z hz hzB => hz ?_
      by_cases h : z ∈ ({p, q} : Set Z)
      · rw [← hLi A hA (hAB ▸ subset_union_left)] at h
        exact Or.inl (Or.inl h.1)
      · exact Or.inr (hW (Or.inr ⟨hzB, h⟩))
    refine ⟨fun z hz h => h.elim (fun hzJ => ?_) fun h => hz (Or.inr (hW (Or.inl h))), hB⟩
    rw [← hAB] at hzJ
    exact hzJ.elim (fun h => hz (Or.inl (Or.inl h))) fun h => disjoint_left.1 hB hz h
  obtain ⟨hV₁J, hV₁J₂⟩ := key J₁ J₂ h₁ hun hint ho₁
  obtain ⟨hV₂J, hV₂J₁⟩ := key J₂ J₁ h₂ (union_comm J₂ J₁ ▸ hun) (inter_comm J₂ J₁ ▸ hint) ho₂
  have hLi' : (J₁ ∪ L) ∩ (J₂ ∪ L) = L := by
    rw [← inter_union_distrib_right, hint, union_eq_right]
    exact pair_subset hL.left_mem hL.right_mem
  refine ⟨hJC₁, hJC₂, disjoint_left.2 fun z hz₁ hz₂ => ?_, Subset.antisymm (fun z hz => ?_) ?_⟩
  · -- two insides with a common point would be equal, and so would be their frontiers
    have hsub : ∀ K K' : Set Z, IsJordanCurve K → IsJordanCurve K' → o ∉ K → o ∉ K' →
        Disjoint (insideFrom o K) K' → z ∈ insideFrom o K → z ∈ insideFrom o K' →
        insideFrom o K ⊆ insideFrom o K' := fun K K' hK hK' hoK hoK' hd hz hz' => by
      rw [hZ.insideFrom_eq_connectedComponentIn hK' hoK' hz']
      exact (hZ.isConnected_insideFrom hK hoK).isPreconnected.subset_connectedComponentIn hz
        fun w hw hwK => disjoint_left.1 hd hw hwK
    have hd : ∀ A B : Set Z, Disjoint (insideFrom o (A ∪ L)) B →
        Disjoint (insideFrom o (A ∪ L)) (B ∪ L) := fun A B h =>
      disjoint_union_right.2 ⟨h, disjoint_left.2 fun w hw hwL => hw (Or.inl (Or.inr hwL))⟩
    have heq := Subset.antisymm (hsub _ _ hJC₁ hJC₂ ho₁ ho₂ (hd _ _ hV₁J₂) hz₁ hz₂)
      (hsub _ _ hJC₂ hJC₁ ho₂ ho₁ (hd _ _ hV₂J₁) hz₂ hz₁)
    have hfr : J₁ ∪ L = J₂ ∪ L := by
      rw [← hZ.frontier_insideFrom hJC₁ ho₁, heq, hZ.frontier_insideFrom hJC₂ ho₂]
    obtain ⟨x, hx, hxp, hxq⟩ := h₁.exists_mem_ne
    have hxL : x ∈ L := hLi' ▸ ⟨Or.inl hx, hfr ▸ Or.inl hx⟩
    exact (hLJ x hxL (hs₁ hx)).elim hxp hxq
  · by_cases hzL : z ∈ L
    · exact Or.inr ⟨hzL, fun h => hz (Or.inl (hpq z h))⟩
    refine Or.inl (by_contra fun hcon => hz (Or.inr ?_))
    have hout : ∀ A ⊆ J, z ∉ insideFrom o (A ∪ L) → z ∈ outsideFrom o (A ∪ L) := fun A hA h =>
      (not_notMem.1 h).resolve_left fun h => h.elim (fun h => hz (Or.inl (hA h))) hzL
    rw [mem_union, not_or] at hcon
    refine connectedComponentIn_mono o (compl_subset_compl.2 ?_)
      (hZ.mem_connectedComponentIn_union (isCompact_of_isJordanCurve hJC₁)
        (isCompact_of_isJordanCurve hJC₂) (hLi'.symm ▸ Or.inr ⟨p, q, hL⟩) (hout _ hs₁ hcon.1)
        (hout _ hs₂ hcon.2))
    exact hun ▸ union_subset_union subset_union_left subset_union_left
  · exact union_subset (union_subset hV₁J hV₂J) fun z hz => (hLU hz.1).resolve_right hz.2

end Jordan
