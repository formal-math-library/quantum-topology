/-
The Jordan curves of a planar space form a system of cells.
-/
import Canon.Lemmas.PlanarSpace.Access
import Canon.Lemmas.PlanarSpace.CellSystem
import Canon.Lemmas.PlanarSpace.Theta

/-!
# The cells of a planar space

Let `Z` be a planar space with a base point `o`.  The Jordan curves that do not pass through `o`
and whose cell is compact form a cell system (`Jordan.IsPlanar.isCellSystem`).
-/

open Set Metric Topology

namespace Jordan

/-- The curve `J` bounds a compact cell with respect to the base point `o`. -/
def BoundsCell {Z : Type*} [TopologicalSpace Z] (o : Z) (J : Set Z) : Prop :=
  IsJordanCurve J ∧ o ∉ J ∧ IsCompact (cellFrom o J)

section Basic

variable {Z : Type*} [TopologicalSpace Z] {o : Z} {J : Set Z}

/-- The inside of a set does not meet the set. -/
theorem disjoint_insideFrom (o : Z) (J : Set Z) : Disjoint (insideFrom o J) J :=
  disjoint_left.2 fun _ hx hx' => hx (Or.inl hx')

/-- The inside and the outside of a set are disjoint. -/
theorem disjoint_insideFrom_outsideFrom (o : Z) (J : Set Z) :
    Disjoint (insideFrom o J) (outsideFrom o J) :=
  disjoint_left.2 fun _ hx hx' => hx (Or.inr hx')

/-- A point off the set lies in its inside or in its outside. -/
theorem mem_insideFrom_or {x : Z} (hx : x ∉ J) : x ∈ insideFrom o J ∨ x ∈ outsideFrom o J := by
  by_contra h
  rw [not_or] at h
  exact h.1 fun h' => h'.elim hx h.2

/-- The base point does not lie in the inside. -/
theorem notMem_insideFrom (ho : o ∉ J) : o ∉ insideFrom o J := fun h =>
  h (Or.inr (mem_connectedComponentIn ho))

/-- The outside of a closed set is open. -/
theorem isOpen_outsideFrom [LocallyConnectedSpace Z] (hJ : IsClosed J) :
    IsOpen (outsideFrom o J) :=
  hJ.isOpen_compl.connectedComponentIn

/-- A connected set that misses `J` and meets the inside of `J` lies in it. -/
theorem subset_insideFrom {S : Set Z} (hS : IsPreconnected S) (hSJ : Disjoint S J) {x : Z}
    (hxS : x ∈ S) (hx : x ∈ insideFrom o J) : S ⊆ insideFrom o J := by
  have hsub : S ⊆ connectedComponentIn Jᶜ x :=
    hS.subset_connectedComponentIn hxS fun _ hz => disjoint_left.1 hSJ hz
  rintro y hy (h | h)
  · exact disjoint_left.1 hSJ hy h
  · have h1 := connectedComponentIn_eq (hsub hy)
    have h2 := connectedComponentIn_eq h
    exact hx (Or.inr (show x ∈ connectedComponentIn Jᶜ o by
      rw [h2, ← h1]; exact mem_connectedComponentIn (disjoint_left.1 hSJ hxS)))

/-- The cell of a closed set is closed. -/
theorem isClosed_cellFrom [LocallyConnectedSpace Z] (hJ : IsClosed J) :
    IsClosed (cellFrom o J) := by
  have h : cellFrom o J = (outsideFrom o J)ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro x (hx | hx) hx'
      exacts [hx (Or.inr hx'), connectedComponentIn_subset _ _ hx' hx]
    · by_cases hxJ : x ∈ J
      exacts [Or.inr hxJ, Or.inl ((mem_insideFrom_or hxJ).resolve_right hx)]
  rw [h]
  exact (isOpen_outsideFrom hJ).isClosed_compl

end Basic

variable {Z : Type*} [MetricSpace Z] [ConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [LocallyCompactSpace Z] [Nontrivial Z] {o : Z} {J : Set Z}

omit [LocallyCompactSpace Z] [Nontrivial Z] in
/-- An open subset of the cell lies in the inside. -/
theorem IsPlanar.subset_insideFrom_of_isOpen (hZ : IsPlanar Z) (hJ : IsJordanCurve J) (ho : o ∉ J)
    {S : Set Z} (hS : IsOpen S) (h : S ⊆ cellFrom o J) : S ⊆ insideFrom o J := by
  intro x hx
  refine (h hx).resolve_right fun hxJ => ?_
  have hx' : x ∈ closure (outsideFrom o J) := by
    rw [← hZ.frontier_outsideFrom hJ ho] at hxJ
    exact frontier_subset_closure hxJ
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx' _ hS hx
  rcases h hy with h1 | h1
  · exact h1 (Or.inr hy')
  · exact connectedComponentIn_subset _ _ hy' h1

omit [Nontrivial Z] in
/-- **The cells of a planar space.** The Jordan curves that bound a compact cell form a cell
system. -/
theorem IsPlanar.isCellSystem (hZ : IsPlanar Z) (o : Z) :
    IsCellSystem (BoundsCell o) (insideFrom o) where
  isJordanCurve hJ := hJ.1
  isOpen hJ := isOpen_insideFrom (isCompact_of_isJordanCurve hJ.1).isClosed
  disjoint {J} _ := disjoint_insideFrom o J
  isCompact hJ := hJ.2.2
  subset_of_isOpen hJ hS h := hZ.subset_insideFrom_of_isOpen hJ.1 hJ.2.1 hS h
  exists_crosscut hJ := hZ.exists_isArc_crosscut hJ.1 hJ.2.1
  cut {J J₁ J₂ L p q} hJ h := by
    obtain ⟨h1, h2, h3, h4⟩ := hZ.insideFrom_eq_union_of_crosscut hJ.1 hJ.2.1 h.left h.right
      h.union_eq h.inter_eq h.arc h.subset
    have hoL : o ∉ L := fun ho => (h.arc_subset_cell ho).elim (notMem_insideFrom hJ.2.1) hJ.2.1
    have key : ∀ A : Set Z, A ⊆ J → IsJordanCurve (A ∪ L) →
        insideFrom o (A ∪ L) ⊆ insideFrom o J → BoundsCell o (A ∪ L) := by
      intro A hA hAL hsub
      refine ⟨hAL, fun ho => ho.elim (fun h => hJ.2.1 (hA h)) hoL, ?_⟩
      refine hJ.2.2.of_isClosed_subset ?_
        (union_subset (hsub.trans subset_union_left)
          (union_subset (hA.trans subset_union_right) h.arc_subset_cell))
      exact isClosed_cellFrom (isCompact_of_isJordanCurve hAL).isClosed
    refine ⟨key J₁ h.left_subset h1 ?_, key J₂ h.right_subset h2 ?_, h3, h4⟩
    · rw [h4]
      exact subset_union_left.trans subset_union_left
    · rw [h4]
      exact subset_union_right.trans subset_union_left

end Jordan
