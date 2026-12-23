/-
The type of a connected component: of a connected space, and of a disjoint sum of two spaces.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.SumComponent

/-!
# Surface types of connected components

`Surface.IsOfType` is a property of a space up to homeomorphism, so the type of a connected
component can be read wherever the component sits.

## Main statements

* `Surface.isOfType_connectedComponent_iff`: in a connected space the component of a point has
  the type of the space;
* `Surface.isOfType_connectedComponent_sumInl_iff`,
  `Surface.isOfType_connectedComponent_sumInr_iff`: a component of a summand of `X ⊕ Y` has the
  same type in the summand and in the sum;
* `Surface.finite_connectedComponents_sum_iff`: a disjoint sum has finitely many components
  exactly when both summands have.
-/

open Set

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g n p : ℕ}

/-- In a connected space the component of a point is the whole space, so it has the type of the
space. -/
theorem isOfType_connectedComponent_iff [ConnectedSpace X] (x : X) :
    IsOfType (connectedComponent x) g n p ↔ IsOfType X g n p := by
  have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  have e : connectedComponent x ≃ₜ X := (Homeomorph.setCongr hx).trans (Homeomorph.Set.univ X)
  exact ⟨fun h => h.of_homeomorph e, fun h => h.of_homeomorph e.symm⟩

/-- The component of a point of the first summand of `X ⊕ Y` has the same type as its component
in `X`. -/
theorem isOfType_connectedComponent_sumInl_iff (a : X) :
    IsOfType (connectedComponent (Sum.inl a : X ⊕ Y)) g n p ↔
      IsOfType (connectedComponent a) g n p := by
  have e : connectedComponent a ≃ₜ connectedComponent (Sum.inl a : X ⊕ Y) :=
    (Topology.IsEmbedding.inl.homeomorphImage (connectedComponent a)).trans
      (Homeomorph.setCongr (connectedComponent_sumInl a).symm)
  exact ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩

/-- The component of a point of the second summand of `X ⊕ Y` has the same type as its
component in `Y`. -/
theorem isOfType_connectedComponent_sumInr_iff (b : Y) :
    IsOfType (connectedComponent (Sum.inr b : X ⊕ Y)) g n p ↔
      IsOfType (connectedComponent b) g n p := by
  have e : connectedComponent b ≃ₜ connectedComponent (Sum.inr b : X ⊕ Y) :=
    (Topology.IsEmbedding.inr.homeomorphImage (connectedComponent b)).trans
      (Homeomorph.setCongr (connectedComponent_sumInr b).symm)
  exact ⟨fun h => h.of_homeomorph e.symm, fun h => h.of_homeomorph e⟩

/-- A disjoint sum of two spaces has finitely many connected components exactly when both
summands have: every component of the sum is a component of one summand. -/
theorem finite_connectedComponents_sum_iff :
    Finite (ConnectedComponents (X ⊕ Y)) ↔
      Finite (ConnectedComponents X) ∧ Finite (ConnectedComponents Y) := by
  constructor
  · intro h
    constructor
    · refine Finite.of_injective (Continuous.connectedComponentsMap
        (continuous_inl : Continuous (Sum.inl : X → X ⊕ Y))) fun c c' hcc => ?_
      obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨a', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inl a : X ⊕ Y) ∈ connectedComponent (Sum.inl a' : X ⊕ Y) :=
        ConnectedComponents.coe_eq_coe'.1 hcc
      rw [connectedComponent_sumInl] at h1
      obtain ⟨a'', ha'', h2⟩ := h1
      rw [Sum.inl_injective h2] at ha''
      exact ConnectedComponents.coe_eq_coe'.2 ha''
    · refine Finite.of_injective (Continuous.connectedComponentsMap
        (continuous_inr : Continuous (Sum.inr : Y → X ⊕ Y))) fun c c' hcc => ?_
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨b', rfl⟩ := ConnectedComponents.surjective_coe c'
      have h1 : (Sum.inr b : X ⊕ Y) ∈ connectedComponent (Sum.inr b' : X ⊕ Y) :=
        ConnectedComponents.coe_eq_coe'.1 hcc
      rw [connectedComponent_sumInr] at h1
      obtain ⟨b'', hb'', h2⟩ := h1
      rw [Sum.inr_injective h2] at hb''
      exact ConnectedComponents.coe_eq_coe'.2 hb''
  · rintro ⟨hX, hY⟩
    refine Finite.of_surjective
      (Sum.elim (Continuous.connectedComponentsMap
          (continuous_inl : Continuous (Sum.inl : X → X ⊕ Y)))
        (Continuous.connectedComponentsMap
          (continuous_inr : Continuous (Sum.inr : Y → X ⊕ Y)))) fun c => ?_
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases z with a | b
    · exact ⟨Sum.inl (a : ConnectedComponents X), rfl⟩
    · exact ⟨Sum.inr (b : ConnectedComponents Y), rfl⟩

end Surface
