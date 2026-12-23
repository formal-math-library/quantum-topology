/-
Which points of a disjoint sum lie in the connected component of a given point.
-/
import Canon.Lemmas.Topology.SumComponent

/-!
# Membership in the connected components of a disjoint sum

In the disjoint sum `X ⊕ Y` two points of the same summand lie in one connected component
exactly when they do in that summand, and a point of one summand never lies in the component
of a point of the other.
-/

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two points of the left summand lie in one component of `X ⊕ Y` exactly when they lie in one
component of `X`. -/
theorem inl_mem_connectedComponent_inl_iff {a b : X} :
    (Sum.inl b : X ⊕ Y) ∈ connectedComponent (Sum.inl a) ↔ b ∈ connectedComponent a := by
  rw [connectedComponent_sumInl]
  exact Sum.inl_injective.mem_set_image

/-- Two points of the right summand lie in one component of `X ⊕ Y` exactly when they lie in one
component of `Y`. -/
theorem inr_mem_connectedComponent_inr_iff {a b : Y} :
    (Sum.inr b : X ⊕ Y) ∈ connectedComponent (Sum.inr a) ↔ b ∈ connectedComponent a := by
  rw [connectedComponent_sumInr]
  exact Sum.inr_injective.mem_set_image

/-- A point of the right summand does not lie in the component of a point of the left one. -/
theorem inr_notMem_connectedComponent_inl {a : X} {b : Y} :
    (Sum.inr b : X ⊕ Y) ∉ connectedComponent (Sum.inl a) := by
  rw [connectedComponent_sumInl]
  rintro ⟨_, -, h⟩
  exact Sum.inl_ne_inr h

/-- A point of the left summand does not lie in the component of a point of the right one. -/
theorem inl_notMem_connectedComponent_inr {a : Y} {b : X} :
    (Sum.inl b : X ⊕ Y) ∉ connectedComponent (Sum.inr a) := by
  rw [connectedComponent_sumInr]
  rintro ⟨_, -, h⟩
  exact Sum.inr_ne_inl h
