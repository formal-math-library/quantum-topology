/-
Peripheral elements of the group of a 3-manifold and its peripheral structure.
-/
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Peripheral
import Canon.Lemmas.FundamentalGroup.Peripheral

/-!
# Peripheral elements

The proofs call a loop in the boundary of a 3-manifold, carried to the base point along a path, a
peripheral class. These are the elements of the subgroups of the official peripheral structure.

## Main result

* `BoundaryLoops.isPeripheralClass_iff`
-/

open FundamentalGroup

namespace Published3.Links.BoundaryLoops

/-- **Peripheral elements.** An element of the fundamental group is peripheral in the sense of the
proofs exactly when it lies in a subgroup of the official peripheral structure. -/
theorem isPeripheralClass_iff {X : Type*} [TopologicalSpace X] {z : X} {g : FundamentalGroup X z} :
    Manifold3.IsPeripheralClass g ↔ ∃ C ∈ peripheralStructureB 3 X z, ∃ K ∈ C, g ∈ K := by
  constructor
  · rintro ⟨y, l, p, hl, rfl⟩
    let a : TopManifold.boundary 3 X := ⟨y, hl ⟨0, l.source⟩⟩
    let l' : Path a a := ⟨⟨fun t => ⟨l t, hl ⟨t, rfl⟩⟩, l.continuous.subtype_mk _⟩,
      Subtype.ext l.source, Subtype.ext l.target⟩
    exact ⟨_, mem_peripheralClasses_iff.2 ⟨a, ⟨p⟩, rfl⟩, _, ⟨p, rfl⟩,
      (mem_peripheralSubgroup_iff_exists_loop _ a p _).2 ⟨l', rfl⟩⟩
  · rintro ⟨_, hC, _, hK, hg⟩
    obtain ⟨a, -, rfl⟩ := mem_peripheralClasses_iff.1 hC
    obtain ⟨p, rfl⟩ := hK
    obtain ⟨l, rfl⟩ := (mem_peripheralSubgroup_iff_exists_loop _ a p _).1 hg
    exact ⟨a, l.map continuous_subtype_val, p, by rintro _ ⟨t, rfl⟩; exact (l t).2, rfl⟩

end Published3.Links.BoundaryLoops
