/-
Partial homeomorphisms which are glued from disjoint ones.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Unions of partial homeomorphisms

## Main result

* `OpenPartialHomeomorph.exists_iUnion`: partial homeomorphisms with disjoint sources and disjoint
  targets are parts of one partial homeomorphism.
-/

open Set Function

/-- **Partial homeomorphisms with disjoint sources and disjoint targets** are parts of one partial
homeomorphism. -/
theorem OpenPartialHomeomorph.exists_iUnion {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty ι] (e : ι → OpenPartialHomeomorph X Y)
    (hs : Pairwise (Disjoint on fun i => (e i).source))
    (ht : Pairwise (Disjoint on fun i => (e i).target)) :
    ∃ j : OpenPartialHomeomorph X Y, j.source = ⋃ i, (e i).source ∧ j.target = ⋃ i, (e i).target ∧
      ∀ i, EqOn j (e i) (e i).source := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let c (x : X) : ι := if h : ∃ i, x ∈ (e i).source then h.choose else i₀
  let d (y : Y) : ι := if h : ∃ i, y ∈ (e i).target then h.choose else i₀
  have hc {i x} (hx : x ∈ (e i).source) : c x = i := by
    have h : ∃ i, x ∈ (e i).source := ⟨i, hx⟩
    by_contra hne
    rw [show c x = h.choose from dif_pos h] at hne
    exact disjoint_left.1 (hs hne) h.choose_spec hx
  have hd {i y} (hy : y ∈ (e i).target) : d y = i := by
    have h : ∃ i, y ∈ (e i).target := ⟨i, hy⟩
    by_contra hne
    rw [show d y = h.choose from dif_pos h] at hne
    exact disjoint_left.1 (ht hne) h.choose_spec hy
  refine ⟨{
    toFun := fun x => e (c x) x
    invFun := fun y => (e (d y)).symm y
    source := ⋃ i, (e i).source
    target := ⋃ i, (e i).target
    map_source' := fun x hx => ?_
    map_target' := fun y hy => ?_
    left_inv' := fun x hx => ?_
    right_inv' := fun y hy => ?_
    open_source := isOpen_iUnion fun i => (e i).open_source
    open_target := isOpen_iUnion fun i => (e i).open_target
    continuousOn_toFun := fun x hx => ?_
    continuousOn_invFun := fun y hy => ?_ }, rfl, rfl, fun i x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hc hi]
    exact mem_iUnion.2 ⟨i, (e i).map_source hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [hd hi]
    exact mem_iUnion.2 ⟨i, (e i).map_target hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [hc hi, hd ((e i).map_source hi), (e i).left_inv hi]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [hd hi, hc ((e i).map_target hi), (e i).right_inv hi]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine (((e i).continuousAt hi).congr ?_).continuousWithinAt
    filter_upwards [(e i).open_source.mem_nhds hi] with z hz
    rw [hc hz]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    refine (((e i).continuousAt_symm hi).congr ?_).continuousWithinAt
    filter_upwards [(e i).open_target.mem_nhds hi] with z hz
    rw [hd hz]
  · exact congrArg (fun i => e i x) (hc hx)
