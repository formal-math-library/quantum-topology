/-
Finite sets of cosets, and the components that homeomorphisms permute.
-/
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite sets of mapping classes

Homeomorphisms of a space that keep a part with finitely many components fall into finitely many
classes such that two in the same class differ by one that keeps each component.

## Main results

* `StatementNotions.OpenModuli.finite_setOf_coset`: a map to a finite type that tells cosets apart.
* `StatementNotions.OpenModuli.exists_component_map`: the classes of homeomorphisms.
-/

open Set Function Topology

namespace StatementNotions.OpenModuli

/-- A set of cosets is finite if a map to a finite type tells them apart. -/
theorem finite_setOf_coset {G : Type*} [Group G] {N : Subgroup G} {T : Type*} [Finite T] (f : G → T)
    {p : G ⧸ N → Prop} (h : ∀ g g' : G, p g → p g' → f g = f g' → g⁻¹ * g' ∈ N) :
    {q | p q}.Finite := by
  have hout : ∀ q : G ⧸ N, ((Quotient.out q : G) : G ⧸ N) = q := Quotient.out_eq
  refine @Set.toFinite _ _ (Finite.of_injective (fun q : {q | p q} => f (Quotient.out q.1))
    fun q q' hq => Subtype.ext ?_)
  rw [← hout q, ← hout q', QuotientGroup.eq]
  exact h _ _ ((hout _).symm ▸ q.2) ((hout _).symm ▸ q'.2) hq

/-- Homeomorphisms that keep a part act on its components, and two with the same action differ by
one that keeps every component. -/
theorem exists_component_map {S : Type*} [TopologicalSpace S] (B : Set S) :
    ∃ f : {φ : S ≃ₜ S // ∀ x, φ x ∈ B ↔ x ∈ B} → ConnectedComponents B → ConnectedComponents B,
      ∀ φ ψ, f φ = f ψ → ∀ x ∈ B, ψ.1.symm (φ.1 x) ∈ connectedComponentIn B x := by
  have hc : ∀ φ : {φ : S ≃ₜ S // ∀ x, φ x ∈ B ↔ x ∈ B},
      Continuous fun x : B => (⟨φ.1 x, (φ.2 x).2 x.2⟩ : B) := fun φ => by fun_prop
  refine ⟨fun φ => (hc φ).connectedComponentsMap, fun φ ψ h x hx => ?_⟩
  have h1 : (⟨φ.1 x, (φ.2 x).2 hx⟩ : B) ∈ connectedComponent (⟨ψ.1 x, (ψ.2 x).2 hx⟩ : B) :=
    ConnectedComponents.coe_eq_coe'.1 (congrFun h (⟨x, hx⟩ : B))
  have h2 : φ.1 x ∈ connectedComponentIn B (ψ.1 x) := by
    rw [connectedComponentIn_eq_image ((ψ.2 x).2 hx)]
    exact ⟨_, h1, rfl⟩
  have h3 : ψ.1 '' B = B := Subset.antisymm (image_subset_iff.2 fun y => (ψ.2 y).2) fun y hy =>
    ⟨ψ.1.symm y, (ψ.2 _).1 (by rwa [ψ.1.apply_symm_apply]), ψ.1.apply_symm_apply y⟩
  have h4 := ψ.1.image_connectedComponentIn hx
  rw [h3] at h4
  rw [← h4] at h2
  obtain ⟨y, hy, hyx⟩ := h2
  rwa [← hyx, ψ.1.symm_apply_apply]

end StatementNotions.OpenModuli
