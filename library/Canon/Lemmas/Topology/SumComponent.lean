/-
Connected components of a disjoint sum of two spaces.
-/
import Mathlib.Topology.Connected.Clopen

/-!
# Connected components of a disjoint sum

The connected component of a point of a summand of `X ⊕ Y` is the copy of its component in that
summand: `connectedComponent_sumInl` and `connectedComponent_sumInr`.
-/

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In the disjoint sum `X ⊕ Y`, the component of a point of `X` is the copy of its component
in `X`. -/
theorem connectedComponent_sumInl (a : X) :
    connectedComponent (Sum.inl a : X ⊕ Y) = Sum.inl '' connectedComponent a := by
  apply Subset.antisymm
  · have h := isConnected_connectedComponent (x := (Sum.inl a : X ⊕ Y))
    have hmem : (Sum.inl a : X ⊕ Y) ∈ connectedComponent (Sum.inl a : X ⊕ Y) :=
      mem_connectedComponent
    rcases Sum.isConnected_iff.1 h with ⟨t, ht, hc⟩ | ⟨t, -, hc⟩
    · rw [hc] at hmem ⊢
      obtain ⟨b, hb, hab⟩ := hmem
      obtain rfl : b = a := Sum.inl_injective hab
      exact image_mono (ht.isPreconnected.subset_connectedComponent hb)
    · rw [hc] at hmem
      obtain ⟨b, -, hb⟩ := hmem
      exact absurd hb (by simp)
  · exact (isPreconnected_connectedComponent.image _ continuous_inl.continuousOn)
      |>.subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩

/-- In the disjoint sum `X ⊕ Y`, the component of a point of `Y` is the copy of its component
in `Y`. -/
theorem connectedComponent_sumInr (b : Y) :
    connectedComponent (Sum.inr b : X ⊕ Y) = Sum.inr '' connectedComponent b := by
  apply Subset.antisymm
  · have h := isConnected_connectedComponent (x := (Sum.inr b : X ⊕ Y))
    have hmem : (Sum.inr b : X ⊕ Y) ∈ connectedComponent (Sum.inr b : X ⊕ Y) :=
      mem_connectedComponent
    rcases Sum.isConnected_iff.1 h with ⟨t, -, hc⟩ | ⟨t, ht, hc⟩
    · rw [hc] at hmem
      obtain ⟨a, -, ha⟩ := hmem
      exact absurd ha (by simp)
    · rw [hc] at hmem ⊢
      obtain ⟨a, ha, hab⟩ := hmem
      obtain rfl : a = b := Sum.inr_injective hab
      exact image_mono (ht.isPreconnected.subset_connectedComponent ha)
  · exact (isPreconnected_connectedComponent.image _ continuous_inr.continuousOn)
      |>.subset_connectedComponent ⟨b, mem_connectedComponent, rfl⟩
