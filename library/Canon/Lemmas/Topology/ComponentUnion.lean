/-
Components of the union of two closed sets.
-/
import Mathlib.Topology.Connected.Clopen

/-!
# Components of a union

Let `A` and `B` be closed sets with finitely many components.  If every component of `B` has at most
one point in `A`, then a component of `A ∪ B` with a point in `A` is a component of `A` together
with the components of `B` at its points.

## Main results

* `Topology.connectedComponentIn_union`: the component of `A ∪ B`.
-/

open Set

namespace Topology

variable {X : Type*} [TopologicalSpace X] {A B M T : Set X}

/-- The components of a closed set are closed. -/
theorem isClosed_connectedComponentIn (hA : IsClosed A) (x : X) :
    IsClosed (connectedComponentIn A x) := by
  by_cases hx : x ∈ A
  · exact isClosed_of_closure_subset <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) hA)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A union of components is closed when every component meets a finite set. -/
theorem isClosed_of_connectedComponentIn_subset (hA : IsClosed A) (hM : M.Finite)
    (hAM : ∀ x ∈ A, (connectedComponentIn A x ∩ M).Nonempty) (hT : T ⊆ A)
    (h : ∀ x ∈ T, connectedComponentIn A x ⊆ T) : IsClosed T := by
  have h1 : T = ⋃ m ∈ M ∩ T, connectedComponentIn A m := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun m hm => h m hm.2)
    obtain ⟨m, hm, hmM⟩ := hAM x (hT hx)
    exact mem_iUnion₂.2 ⟨m, ⟨hmM, h x hx hm⟩,
      connectedComponentIn_eq hm ▸ mem_connectedComponentIn (hT hx)⟩
  rw [h1]
  exact (hM.inter_of_left T).isClosed_biUnion fun m _ => isClosed_connectedComponentIn hA m

/-- **Components of a union.**  When each component of `B` has at most one point in `A`, the
component of `A ∪ B` at a point of `A` consists of the component of `A` and of the components of `B`
at its points. -/
theorem connectedComponentIn_union (hA : IsClosed A) (hB : IsClosed B) (hM : M.Finite)
    (hAM : ∀ x ∈ A, (connectedComponentIn A x ∩ M).Nonempty)
    (hBM : ∀ x ∈ B, (connectedComponentIn B x ∩ M).Nonempty)
    (hw : ∀ x ∈ B, (connectedComponentIn B x ∩ A).Subsingleton) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x ∪
      {y ∈ B | (connectedComponentIn B y ∩ connectedComponentIn A x).Nonempty} := by
  set K := connectedComponentIn A x
  set S := {y ∈ B | (connectedComponentIn B y ∩ K).Nonempty}
  have hKA : K ⊆ A := connectedComponentIn_subset _ _
  have hxK : x ∈ K := mem_connectedComponentIn hx
  refine Subset.antisymm ?_ ?_
  · -- the rest is closed too
    have h1 : IsClosed (K ∪ S) := (isClosed_connectedComponentIn hA x).union <|
      isClosed_of_connectedComponentIn_subset hB hM hBM (fun y hy => hy.1) fun y hy z hz => by
        refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
        rw [← connectedComponentIn_eq hz]
        exact hy.2
    have h2 : IsClosed (A \ K ∪ B \ S) := by
      refine (isClosed_of_connectedComponentIn_subset hA hM hAM sdiff_subset fun y hy z hz =>
        ⟨connectedComponentIn_subset _ _ hz, fun hzK => hy.2 ?_⟩).union
        (isClosed_of_connectedComponentIn_subset hB hM hBM sdiff_subset fun y hy z hz =>
          ⟨connectedComponentIn_subset _ _ hz, fun hzS => hy.2 ⟨hy.1, ?_⟩⟩)
      · show y ∈ connectedComponentIn A x
        rw [connectedComponentIn_eq hzK, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hy.1
      · rw [connectedComponentIn_eq hz]
        exact hzS.2
    have h3 : Disjoint (K ∪ S) (A \ K ∪ B \ S) := by
      rw [disjoint_left]
      rintro y (hy | hy) (hy' | hy')
      · exact hy'.2 hy
      · exact hy'.2 ⟨hy'.1, y, mem_connectedComponentIn hy'.1, hy⟩
      · obtain ⟨z, hz, hzK⟩ := hy.2
        exact hy'.2 (hw y hy.1 ⟨hz, hKA hzK⟩ ⟨mem_connectedComponentIn hy.1, hy'.1⟩ ▸ hzK)
      · exact hy'.2 hy
    have h4 : A ∪ B ⊆ K ∪ S ∪ (A \ K ∪ B \ S) := by
      rintro y (hy | hy)
      · by_cases h : y ∈ K
        exacts [Or.inl (Or.inl h), Or.inr (Or.inl ⟨hy, h⟩)]
      · by_cases h : y ∈ S
        exacts [Or.inl (Or.inr h), Or.inr (Or.inr ⟨hy, h⟩)]
    intro y hy
    by_contra hyS
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      h1 h2 ((connectedComponentIn_subset (A ∪ B) x).trans h4)
      ⟨x, mem_connectedComponentIn (Or.inl hx), Or.inl hxK⟩
      ⟨y, hy, (h4 (connectedComponentIn_subset _ _ hy)).resolve_left hyS⟩
    exact disjoint_left.1 h3 hz hz'
  · refine union_subset (connectedComponentIn_mono x subset_union_left) fun y hy => ?_
    obtain ⟨z, hz, hzK⟩ := hy.2
    rw [connectedComponentIn_eq (connectedComponentIn_mono x subset_union_left hzK :
      z ∈ connectedComponentIn (A ∪ B) x)]
    refine connectedComponentIn_mono z subset_union_right ?_
    rw [← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1

end Topology
