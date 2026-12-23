/-
Compact sets that are locally connected have finitely many connected components.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

/-!
# Components of compact, locally connected sets

A compact subset `Γ` of a topological space each of whose points has a neighbourhood `U` with
`Γ ∩ U` preconnected has finitely many connected components.

## Main statements

* `IsCompact.exists_finset_forall_mem_connectedComponentIn`: finitely many points of `Γ` such that
  every point of `Γ` lies in the component of one of them.
* `IsCompact.finite_connectedComponents_of_forall_exists_isPreconnected`: the subspace `Γ` has
  finitely many connected components.
-/

open Set

variable {X : Type*} [TopologicalSpace X] {Γ : Set X}

/-- If every point of the compact set `Γ` has an open neighbourhood `U` such that `Γ ∩ U` is
preconnected, then there are finitely many points of `Γ` such that every point of `Γ` lies in the
connected component, in `Γ`, of one of them. -/
theorem IsCompact.exists_finset_forall_mem_connectedComponentIn (hΓ : IsCompact Γ)
    (h : ∀ p ∈ Γ, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsPreconnected (Γ ∩ U)) :
    ∃ s : Finset X, (∀ q ∈ s, q ∈ Γ) ∧ ∀ p ∈ Γ, ∃ q ∈ s, p ∈ connectedComponentIn Γ q := by
  choose! U hUo hUp hUc using h
  obtain ⟨s, hsΓ, hs⟩ := hΓ.elim_nhds_subcover U fun p hp => (hUo p hp).mem_nhds (hUp p hp)
  refine ⟨s, hsΓ, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hs hp)
  exact ⟨q, hq, (hUc q (hsΓ q hq)).subset_connectedComponentIn ⟨hsΓ q hq, hUp q (hsΓ q hq)⟩
    inter_subset_left ⟨hp, hpq⟩⟩

/-- A compact set each of whose points has an open neighbourhood `U` such that `Γ ∩ U` is
preconnected has, as a subspace, finitely many connected components. -/
theorem IsCompact.finite_connectedComponents_of_forall_exists_isPreconnected (hΓ : IsCompact Γ)
    (h : ∀ p ∈ Γ, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ IsPreconnected (Γ ∩ U)) :
    Finite (ConnectedComponents ↥Γ) := by
  obtain ⟨s, hsΓ, hs⟩ := hΓ.exists_finset_forall_mem_connectedComponentIn h
  let f : ↥s → ConnectedComponents ↥Γ := fun q => ConnectedComponents.mk ⟨q, hsΓ q q.2⟩
  refine Finite.of_surjective f fun c => ?_
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨q, hq, hpq⟩ := hs p p.2
  refine ⟨⟨q, hq⟩, ?_⟩
  rw [connectedComponentIn_eq_image (hsΓ q hq)] at hpq
  obtain ⟨p', hp', hpp'⟩ := hpq
  have : p' = p := Subtype.ext hpp'
  subst this
  exact (ConnectedComponents.coe_eq_coe'.2 hp').symm
