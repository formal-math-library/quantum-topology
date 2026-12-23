/-
Divisions of a set into finitely many disjoint closed connected parts.
-/
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# Closed connected parts

A set that is a finite union of disjoint closed connected sets is so in one way only.

## Main results

* `Set.image_connectedComponentIn_sUnion`: the parts are the components of their union.
* `Set.eq_of_sUnion_eq_of_isConnected`: the parts are determined by their union.
* `Set.natCard_eq_of_iUnion_eq_of_isConnected`: so is their number.
-/

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- A connected set in a finite union of disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isConnected {𝒜 : Set (Set X)} (hf : 𝒜.Finite) (hc : ∀ A ∈ 𝒜, IsClosed A)
    (hd : 𝒜.PairwiseDisjoint id) {K : Set X} (hK : IsConnected K) (hsub : K ⊆ ⋃₀ 𝒜) :
    ∃ A ∈ 𝒜, K ⊆ A := by
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨A, hA, hxA⟩ := hsub hx
  have hne : ∀ {B}, B ∈ 𝒜 \ {A} → Disjoint A B := fun hB => hd hA hB.1 (Ne.symm hB.2)
  refine ⟨A, hA, (isPreconnected_iff_subset_of_disjoint_closed.1 hK.isPreconnected A
    (⋃₀ (𝒜 \ {A})) (hc A hA)
    (sUnion_eq_biUnion ▸ hf.sdiff.isClosed_biUnion fun B hB => hc B hB.1)
    (fun y hy => ?_) ?_).resolve_right fun h => ?_⟩
  · obtain ⟨B, hB, hyB⟩ := hsub hy
    by_cases h : B = A
    · exact Or.inl (h ▸ hyB)
    · exact Or.inr ⟨B, ⟨hB, h⟩, hyB⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro y ⟨-, hy, B, hB, hyB⟩
    exact disjoint_left.1 (hne hB) hy hyB
  · obtain ⟨B, hB, hxB⟩ := h hx
    exact disjoint_left.1 (hne hB) hxA hxB

/-- The components of a finite union of disjoint closed connected sets are these sets. -/
theorem image_connectedComponentIn_sUnion {𝒜 : Set (Set X)} (hf : 𝒜.Finite)
    (hc : ∀ A ∈ 𝒜, IsClosed A ∧ IsConnected A) (hd : 𝒜.PairwiseDisjoint id) :
    connectedComponentIn (⋃₀ 𝒜) '' ⋃₀ 𝒜 = 𝒜 := by
  have key : ∀ A ∈ 𝒜, ∀ x ∈ A, connectedComponentIn (⋃₀ 𝒜) x = A := fun A hA x hx => by
    have hx' : x ∈ ⋃₀ 𝒜 := ⟨A, hA, hx⟩
    obtain ⟨B, hB, h⟩ := exists_subset_of_isConnected hf (fun A hA => (hc A hA).1) hd
      (isConnected_connectedComponentIn_iff.2 hx') (connectedComponentIn_subset _ _)
    obtain rfl := hd.elim_set hA hB x hx (h (mem_connectedComponentIn hx'))
    exact h.antisymm ((hc A hA).2.isPreconnected.subset_connectedComponentIn hx
      (subset_sUnion_of_mem hA))
  ext A
  constructor
  · rintro ⟨x, ⟨A, hA, hx⟩, rfl⟩
    rwa [key A hA x hx]
  · intro hA
    obtain ⟨x, hx⟩ := (hc A hA).2.nonempty
    exact ⟨x, ⟨A, hA, hx⟩, key A hA x hx⟩

/-- Two finite families of disjoint closed connected sets with the same union are the same. -/
theorem eq_of_sUnion_eq_of_isConnected {𝒜 ℬ : Set (Set X)} (hf : 𝒜.Finite) (hf' : ℬ.Finite)
    (hc : ∀ A ∈ 𝒜, IsClosed A ∧ IsConnected A) (hc' : ∀ B ∈ ℬ, IsClosed B ∧ IsConnected B)
    (hd : 𝒜.PairwiseDisjoint id) (hd' : ℬ.PairwiseDisjoint id) (h : ⋃₀ 𝒜 = ⋃₀ ℬ) : 𝒜 = ℬ := by
  rw [← image_connectedComponentIn_sUnion hf hc hd, h,
    image_connectedComponentIn_sUnion hf' hc' hd']

omit [TopologicalSpace X] in
/-- Disjoint non-empty sets are different. -/
private theorem injective_and_pairwiseDisjoint {I : Type*} {F : I → Set X}
    (hF : ∀ i, (F i).Nonempty) (hd : ∀ i i', (F i ∩ F i').Nonempty → i = i') :
    F.Injective ∧ (range F).PairwiseDisjoint id := by
  refine ⟨fun i i' h => hd i i' ?_, ?_⟩
  · rw [h, inter_self]
    exact hF i'
  · rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ hne
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h =>
      hne (congrArg F (hd i i' h)))

/-- Two finite families of disjoint closed connected sets with the same union have equally many
members. -/
theorem natCard_eq_of_iUnion_eq_of_isConnected {I J : Type*} [Finite I] [Finite J] {F : I → Set X}
    {G : J → Set X} (hF : ∀ i, IsClosed (F i) ∧ IsConnected (F i))
    (hG : ∀ j, IsClosed (G j) ∧ IsConnected (G j))
    (hFd : ∀ i i', (F i ∩ F i').Nonempty → i = i') (hGd : ∀ j j', (G j ∩ G j').Nonempty → j = j')
    (h : ⋃ i, F i = ⋃ j, G j) : Nat.card I = Nat.card J := by
  obtain ⟨h1, h2⟩ := injective_and_pairwiseDisjoint (fun i => (hF i).2.nonempty) hFd
  obtain ⟨h3, h4⟩ := injective_and_pairwiseDisjoint (fun j => (hG j).2.nonempty) hGd
  have h5 := eq_of_sUnion_eq_of_isConnected (finite_range F) (finite_range G)
    (forall_mem_range.2 hF) (forall_mem_range.2 hG) h2 h4 (by rw [sUnion_range, sUnion_range, h])
  rw [← Nat.card_range_of_injective h1, h5, Nat.card_range_of_injective h3]

end Set
