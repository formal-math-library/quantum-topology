/-
The components of a finite union of closed preconnected sets that may meet.
-/
import Mathlib.Topology.Connected.Clopen

/-!
# Components of a finite union of closed preconnected sets

A component of such a union is the union of some of the sets, and it is open in the union.  So
its frontier is its share of the frontier of the union.

## Main results

* `connectedComponentIn_subset_biUnion_of_disjoint`: a separated family holds the component.
* `exists_biUnion_eq_connectedComponentIn`: the component is the union of the sets inside it.
* `frontier_connectedComponentIn_of_iUnion`: the frontier of a component.
-/

open Set

variable {X ι : Type*} [TopologicalSpace X] [Finite ι] {K : ι → Set X}

/-- A component that meets a set of a subfamily, none of which meets a set outside the subfamily,
lies in the union of the subfamily. -/
theorem connectedComponentIn_subset_biUnion_of_disjoint (hK : ∀ i, IsClosed (K i)) {J : Set ι}
    (hJ : ∀ i ∈ J, ∀ j ∉ J, Disjoint (K i) (K j)) {i : ι} (hi : i ∈ J) {x : X} (hx : x ∈ K i) :
    connectedComponentIn (⋃ i, K i) x ⊆ ⋃ i ∈ J, K i := by
  intro y hy
  by_contra hyJ
  have hcover : connectedComponentIn (⋃ i, K i) x ⊆ (⋃ i ∈ J, K i) ∪ ⋃ i ∈ Jᶜ, K i := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
    rcases em (j ∈ J) with h | h
    · exact Or.inl (mem_iUnion₂.2 ⟨j, h, hj⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    ((toFinite J).isClosed_biUnion fun i _ => hK i)
    ((toFinite Jᶜ).isClosed_biUnion fun i _ => hK i) hcover
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩), mem_iUnion₂.2 ⟨i, hi, hx⟩⟩
    ⟨y, hy, (hcover hy).resolve_left hyJ⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 hz'
  exact disjoint_left.1 (hJ a ha b hb) hza hzb

omit [Finite ι] in
/-- A component is the union of the sets inside it, and each other set misses it. -/
theorem exists_biUnion_eq_connectedComponentIn (hK : ∀ i, IsPreconnected (K i)) (x : X) :
    (⋃ i ∈ {i | K i ⊆ connectedComponentIn (⋃ i, K i) x}, K i) =
        connectedComponentIn (⋃ i, K i) x ∧
      ∀ i, ¬ K i ⊆ connectedComponentIn (⋃ i, K i) x →
        Disjoint (K i) (connectedComponentIn (⋃ i, K i) x) := by
  have key : ∀ i, ∀ y ∈ K i, y ∈ connectedComponentIn (⋃ i, K i) x →
      K i ⊆ connectedComponentIn (⋃ i, K i) x := fun i y hy hyc => by
    rw [connectedComponentIn_eq hyc]
    exact (hK i).subset_connectedComponentIn hy (subset_iUnion K i)
  refine ⟨Subset.antisymm (iUnion₂_subset fun i hi => hi) fun y hy => ?_,
    fun i hi => disjoint_left.2 fun y hy hyc => hi (key i y hy hyc)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
  exact mem_iUnion₂.2 ⟨i, key i y hi hy, hi⟩

/-- The components are closed, and the frontier of one is its share of the frontier of the
union. -/
theorem frontier_connectedComponentIn_of_iUnion (hK : ∀ i, IsClosed (K i))
    (hK' : ∀ i, IsPreconnected (K i)) (x : X) :
    frontier (connectedComponentIn (⋃ i, K i) x) =
      connectedComponentIn (⋃ i, K i) x ∩ frontier (⋃ i, K i) := by
  obtain ⟨he, hd⟩ := exists_biUnion_eq_connectedComponentIn hK' x
  set W := connectedComponentIn (⋃ i, K i) x
  have hW : IsClosed W := he ▸ (toFinite _).isClosed_biUnion fun i _ => hK i
  have hO : IsClosed (⋃ i ∈ {i | ¬ K i ⊆ W}, K i) := (toFinite _).isClosed_biUnion fun i _ => hK i
  rw [hW.frontier_eq, (isClosed_iUnion_of_finite hK).frontier_eq]
  ext y
  refine ⟨fun ⟨hy, hyi⟩ => ⟨hy, connectedComponentIn_subset _ _ hy, fun hU => hyi ?_⟩,
    fun ⟨hy, _, hyU⟩ => ⟨hy, fun hyi => hyU (interior_mono (connectedComponentIn_subset _ _) hyi)⟩⟩
  refine interior_maximal (t := interior (⋃ i, K i) ∩ (⋃ i ∈ {i | ¬ K i ⊆ W}, K i)ᶜ) ?_
    (isOpen_interior.inter hO.isOpen_compl) ⟨hU, fun hyO => ?_⟩
  · rintro z ⟨hz, hzO⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (interior_subset hz)
    exact not_not.1 (fun h => hzO (mem_iUnion₂.2 ⟨i, h, hi⟩)) hi
  · obtain ⟨i, hi, hyK⟩ := mem_iUnion₂.1 hyO
    exact disjoint_left.1 (hd i hi) hyK hy
