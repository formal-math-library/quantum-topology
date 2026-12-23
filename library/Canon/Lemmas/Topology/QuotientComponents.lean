/-
The components of a quotient of a space with finitely many components.
-/
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Components of a quotient

A quotient map from a space with finitely many components joins some of these components; the
classes of joined components are the components of the quotient.

## Main results

* `Topology.IsQuotientMap.card_connectedComponents_eq`
-/

open Set Function

namespace Topology

variable {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]

/-- The components of a quotient of a space with finitely many components are the classes of
components that it joins. -/
theorem IsQuotientMap.card_connectedComponents_eq [Finite (ConnectedComponents Z)] {f : Z → Y}
    (hf : IsQuotientMap f) :
    Nat.card (ConnectedComponents Y) = Nat.card (Quot fun c d : ConnectedComponents Z ↦
      ∃ x y : Z, ↑x = c ∧ ↑y = d ∧ f x = f y) := by
  set r : ConnectedComponents Z → ConnectedComponents Z → Prop := fun c d ↦
    ∃ x y : Z, ↑x = c ∧ ↑y = d ∧ f x = f y with hr
  let g : Quot r → ConnectedComponents Y := Quot.lift hf.continuous.connectedComponentsMap (by
    rintro _ _ ⟨x, y, rfl, rfl, hxy⟩
    rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk, hxy])
  refine (Nat.card_eq_of_bijective g ⟨?_, ?_⟩).symm
  · rintro ⟨c⟩ ⟨d⟩ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    have h' : (f x : ConnectedComponents Y) = f y := h
    set W : Set Z := {z | Quot.mk r z = Quot.mk r x}
    have hW : IsClopen W := (isClopen_discrete {c | Quot.mk r c = Quot.mk r x}).preimage
      ConnectedComponents.continuous_coe
    have hsat : f ⁻¹' (f '' W) = W := by
      refine (subset_preimage_image f W).antisymm' ?_
      rintro z ⟨w, hw, hwz⟩
      exact (Quot.sound ⟨z, w, rfl, rfl, hwz.symm⟩).trans hw
    have hfW : IsClopen (f '' W) := by rwa [← hf.isClopen_preimage, hsat]
    have hy : f y ∈ f '' W := hfW.connectedComponent_subset ⟨x, rfl, rfl⟩
      (ConnectedComponents.coe_eq_coe.1 h' ▸ mem_connectedComponent)
    exact (hsat ▸ hy : y ∈ W).symm
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨x, rfl⟩ := hf.surjective y
    exact ⟨Quot.mk r x, rfl⟩

end Topology
