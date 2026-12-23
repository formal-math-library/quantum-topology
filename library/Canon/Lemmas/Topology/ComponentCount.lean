/-
Counting the connected components of a union of connected components.
-/
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Components of a union of components

Let `X` be a subset of a topological space with finitely many connected components, and let `Y`
be a subset of `X` that contains, with each of its points, the whole component of that point in
`X`.  Then the components of `Y` are components of `X`; if `Y` is not all of `X` there are
strictly fewer of them.

## Main statements

* `Set.finite_range_connectedComponentIn`: a set with finitely many components has finitely many
  sets of the form `connectedComponentIn X x`.
* `Set.injective_connectedComponentsMap_inclusion`: the components of such a `Y` embed into the
  components of `X`.
* `Set.card_connectedComponents_lt`: the count.
-/

open Set

namespace Set

variable {α : Type*} [TopologicalSpace α] {X Y : Set α}

/-- A set with finitely many connected components has finitely many subsets of the form
`connectedComponentIn X x`: the components, and the empty set for `x` outside `X`. -/
theorem finite_range_connectedComponentIn (X : Set α) [Finite (ConnectedComponents ↥X)] :
    (range fun x => connectedComponentIn X x).Finite := by
  refine ((finite_range fun c : ConnectedComponents ↥X =>
    ((↑) '' (ConnectedComponents.mk ⁻¹' {c}) : Set α)).insert ∅).subset ?_
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ X
  · refine Or.inr ⟨ConnectedComponents.mk ⟨x, hx⟩, ?_⟩
    change (↑) '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (⟨x, hx⟩ : ↥X)}) =
      connectedComponentIn X x
    rw [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hx]
  · exact Or.inl (connectedComponentIn_eq_empty hx)

/-- If `Y ⊆ X` contains the component in `X` of each of its points, two points of `Y` in the same
component of `X` are in the same component of `Y`: the map induced on sets of components by the
inclusion is injective. -/
theorem injective_connectedComponentsMap_inclusion (hYX : Y ⊆ X)
    (hY : ∀ y ∈ Y, connectedComponentIn X y ⊆ Y) :
    Function.Injective (continuous_inclusion hYX).connectedComponentsMap := by
  intro a b hab
  induction a using Quotient.inductionOn' with | h y => ?_
  induction b using Quotient.inductionOn' with | h y' => ?_
  change (continuous_inclusion hYX).connectedComponentsMap (ConnectedComponents.mk y) =
    (continuous_inclusion hYX).connectedComponentsMap (ConnectedComponents.mk y') at hab
  rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
    ConnectedComponents.coe_eq_coe'] at hab
  change ConnectedComponents.mk y = ConnectedComponents.mk y'
  rw [ConnectedComponents.coe_eq_coe']
  -- the component of `y'` in `X`, seen in `Y`, is a connected set through `y` and `y'`
  set S : Set α := connectedComponentIn X (y' : α) with hS
  have hSY : S ⊆ Y := hY y' y'.2
  have hy'S : (y' : α) ∈ S := mem_connectedComponentIn (hYX y'.2)
  have hyS : (y : α) ∈ S := by
    rw [hS, connectedComponentIn_eq_image (hYX y'.2)]
    exact ⟨inclusion hYX y, hab, rfl⟩
  have hpre : IsPreconnected ((↑) ⁻¹' S : Set ↥Y) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hSY]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponent (x := y') hy'S hyS

/-- A proper subset that is a union of connected components of a set with finitely many
components has finitely many components, and fewer than the set. -/
theorem card_connectedComponents_lt [Finite (ConnectedComponents ↥X)] (hYX : Y ⊆ X)
    (hne : Y ≠ X) (hY : ∀ y ∈ Y, connectedComponentIn X y ⊆ Y) :
    Finite (ConnectedComponents ↥Y) ∧
      Nat.card (ConnectedComponents ↥Y) < Nat.card (ConnectedComponents ↥X) := by
  have hinj := injective_connectedComponentsMap_inclusion hYX hY
  have hfin : Finite (ConnectedComponents ↥Y) := Finite.of_injective _ hinj
  refine ⟨hfin, ?_⟩
  obtain ⟨x, hxX, hxY⟩ : ∃ x ∈ X, x ∉ Y := by
    by_contra hcon
    push Not at hcon
    exact hne (Subset.antisymm hYX hcon)
  have hnot : (ConnectedComponents.mk (⟨x, hxX⟩ : ↥X)) ∉
      range (continuous_inclusion hYX).connectedComponentsMap := by
    rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn' with | h y => ?_
    change (continuous_inclusion hYX).connectedComponentsMap (ConnectedComponents.mk y) = _ at ha
    rw [Continuous.connectedComponentsMap_mk, ConnectedComponents.coe_eq_coe'] at ha
    refine hxY (hY y y.2 ?_)
    rw [connectedComponentIn_eq_image (hYX y.2)]
    exact ⟨⟨x, hxX⟩, (connectedComponent_eq_iff_mem.2 ha) ▸ mem_connectedComponent, rfl⟩
  have := Fintype.ofFinite (ConnectedComponents ↥X)
  have := Fintype.ofFinite (ConnectedComponents ↥Y)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem _ hinj hnot

end Set
