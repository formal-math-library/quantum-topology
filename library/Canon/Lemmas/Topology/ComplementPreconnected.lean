/-
Closed sets which do not disconnect, from a cover by open sets which they do not disconnect.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Closed sets which do not disconnect

Let a closed set `C` of a preconnected space be covered by open sets, each of which has a
preconnected part off `C` dense in it.  Then the complement of `C` is preconnected.

## Main results

* `IsClosed.isPreconnected_compl_of_iUnion`.
-/

open Set

/-- A closed set covered by open sets `V j`, each with `V j \ C` preconnected and dense in `V j`,
does not disconnect a preconnected space. -/
theorem IsClosed.isPreconnected_compl_of_iUnion {Y J : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] {C : Set Y} (hC : IsClosed C) {V : J → Set Y} (hV : ∀ j, IsOpen (V j))
    (hcov : C ⊆ ⋃ j, V j) (hpre : ∀ j, IsPreconnected (V j \ C))
    (hdense : ∀ j, V j ⊆ closure (V j \ C)) : IsPreconnected Cᶜ := by
  intro U₁ U₂ h₁ h₂ hsub hne₁ hne₂
  by_contra hd
  have hside : ∀ j, V j \ C ⊆ U₁ ∨ V j \ C ⊆ U₂ := fun j => by
    by_contra! hh
    obtain ⟨x, hx, hx₁⟩ := not_subset.1 hh.1
    obtain ⟨y, hy, hy₂⟩ := not_subset.1 hh.2
    obtain ⟨z, hz, hz'⟩ := hpre j U₁ U₂ h₁ h₂ (fun w hw => hsub hw.2)
      ⟨y, hy, (hsub hy.2).resolve_right hy₂⟩ ⟨x, hx, (hsub hx.2).resolve_left hx₁⟩
    exact hd ⟨z, hz.2, hz'⟩
  set A : Set Y → Set Y := fun U => U ∩ Cᶜ ∪ ⋃ j ∈ {j | V j \ C ⊆ U}, V j with hA
  have hAo : ∀ U, IsOpen U → IsOpen (A U) := fun U hU =>
    (hU.inter hC.isOpen_compl).union (isOpen_biUnion fun j _ => hV j)
  have hAC : ∀ U, A U ∩ Cᶜ ⊆ U := by
    rintro U y ⟨hy | hy, hyC⟩
    · exact hy.1
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      exact hj ⟨hyj, hyC⟩
  obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_univ (A U₁) (A U₂) (hAo _ h₁) (hAo _ h₂)
    (fun y _ => by
      by_cases hy : y ∈ C
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
        exact (hside j).imp (fun h => Or.inr (mem_biUnion h hj))
          fun h => Or.inr (mem_biUnion h hj)
      · exact (hsub hy).imp (fun h => Or.inl ⟨h, hy⟩) fun h => Or.inl ⟨h, hy⟩)
    (hne₁.elim fun y hy => ⟨y, trivial, Or.inl ⟨hy.2, hy.1⟩⟩)
    (hne₂.elim fun y hy => ⟨y, trivial, Or.inl ⟨hy.2, hy.1⟩⟩)
  obtain ⟨y, ⟨hy₁, hy₂⟩, hyC⟩ : ∃ y ∈ A U₁ ∩ A U₂, y ∉ C := by
    by_cases hzC : z ∈ C
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hzC)
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hdense j hj) _ ((hAo _ h₁).inter (hAo _ h₂))
        ⟨hz₁, hz₂⟩
      exact ⟨y, hy, hy'.2⟩
    · exact ⟨z, ⟨hz₁, hz₂⟩, hzC⟩
  exact hd ⟨y, hyC, hAC _ ⟨hy₁, hyC⟩, hAC _ ⟨hy₂, hyC⟩⟩
