/-
The number of connected components of a connected space and of a disjoint sum of two connected
spaces.
-/
import Canon.Lemmas.Topology.SumComponent
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the components of a disjoint sum of connected spaces

A connected space has one connected component, and the disjoint sum of two connected spaces has
two: `card_connectedComponents_eq_one` and `card_connectedComponents_sum_eq_two`.
-/

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a connected space any two points have the same class in the set of connected
components. -/
theorem connectedComponents_mk_eq_mk [PreconnectedSpace X] (a b : X) :
    ConnectedComponents.mk a = ConnectedComponents.mk b := by
  rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ a

/-- A connected space has exactly one connected component. -/
theorem card_connectedComponents_eq_one [ConnectedSpace X] :
    Nat.card (ConnectedComponents X) = 1 := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun c c' => ?_⟩, ⟨ConnectedComponents.mk x₀⟩⟩
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe c'
  exact connectedComponents_mk_eq_mk a b

/-- The connected components of the disjoint sum of two connected spaces correspond to the two
summands: `true` for the component of the left summand, `false` for that of the right one. -/
noncomputable def connectedComponentsSumEquivBool [ConnectedSpace X] [ConnectedSpace Y] :
    ConnectedComponents (X ⊕ Y) ≃ Bool where
  toFun := Quotient.lift (Sum.elim (fun _ => true) (fun _ => false)) (by
    rintro (a | a) (b | b) hab
    · rfl
    · have h1 : connectedComponent (Sum.inl a : X ⊕ Y) = connectedComponent (Sum.inr b) := hab
      have h2 : (Sum.inl a : X ⊕ Y) ∈ connectedComponent (Sum.inr b : X ⊕ Y) := by
        rw [← h1]
        exact mem_connectedComponent
      rw [connectedComponent_sumInr] at h2
      obtain ⟨c, -, hc⟩ := h2
      exact absurd hc (by simp)
    · have h1 : connectedComponent (Sum.inr a : X ⊕ Y) = connectedComponent (Sum.inl b) := hab
      have h2 : (Sum.inr a : X ⊕ Y) ∈ connectedComponent (Sum.inl b : X ⊕ Y) := by
        rw [← h1]
        exact mem_connectedComponent
      rw [connectedComponent_sumInl] at h2
      obtain ⟨c, -, hc⟩ := h2
      exact absurd hc (by simp)
    · rfl)
  invFun b := if b then ConnectedComponents.mk (Sum.inl (Classical.arbitrary X))
    else ConnectedComponents.mk (Sum.inr (Classical.arbitrary Y))
  left_inv c := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases p with a | b
    · change ConnectedComponents.mk (Sum.inl (Classical.arbitrary X) : X ⊕ Y) =
        ConnectedComponents.mk (Sum.inl a)
      rw [ConnectedComponents.coe_eq_coe', connectedComponent_sumInl,
        PreconnectedSpace.connectedComponent_eq_univ]
      exact ⟨_, mem_univ _, rfl⟩
    · change ConnectedComponents.mk (Sum.inr (Classical.arbitrary Y) : X ⊕ Y) =
        ConnectedComponents.mk (Sum.inr b)
      rw [ConnectedComponents.coe_eq_coe', connectedComponent_sumInr,
        PreconnectedSpace.connectedComponent_eq_univ]
      exact ⟨_, mem_univ _, rfl⟩
  right_inv b := by
    cases b <;> rfl

/-- The disjoint sum of two connected spaces has exactly two connected components. -/
theorem card_connectedComponents_sum_eq_two [ConnectedSpace X] [ConnectedSpace Y] :
    Nat.card (ConnectedComponents (X ⊕ Y)) = 2 := by
  rw [Nat.card_congr connectedComponentsSumEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]
