/-
The connected components of a finite disjoint union of closed connected sets.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Defs

/-!
# Finite disjoint unions of closed connected sets

The connected components of the union of finitely many pairwise disjoint closed connected sets
are these sets, and a homeomorphism which carries one such union to another matches the sets.

## Main results

* `IsPreconnected.subset_of_subset_iUnion_of_pairwise_disjoint`: a preconnected subset of the
  union which meets one of the sets lies in it.
* `connectedComponentIn_iUnion_eq_of_pairwise_disjoint`: the components of the union.
* `exists_equiv_image_eq_of_image_iUnion`: a homeomorphism between two such unions permutes the
  sets.
-/

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A preconnected subset of a finite union of pairwise disjoint closed sets which meets one of
the sets lies in this set. -/
theorem IsPreconnected.subset_of_subset_iUnion_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {K : ι → Set X} (hKc : ∀ i, IsClosed (K i)) (hKd : Pairwise (Function.onFun Disjoint K))
    {S : Set X} (hS : IsPreconnected S) (hSK : S ⊆ ⋃ i, K i) {i : ι}
    (hi : (S ∩ K i).Nonempty) : S ⊆ K i := by
  by_contra hnot
  obtain ⟨x, hxS, hxi⟩ := not_subset.1 hnot
  -- the union of the other sets is closed
  have hL : IsClosed (⋃ j : {j // j ≠ i}, K j) := isClosed_iUnion_of_finite fun j => hKc j
  have hcover : S ⊆ K i ∪ ⋃ j : {j // j ≠ i}, K j := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hSK hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hxL : x ∈ ⋃ j : {j // j ≠ i}, K j := (hcover hxS).resolve_left hxi
  obtain ⟨y, -, hyi, hyL⟩ :=
    isPreconnected_closed_iff.1 hS _ _ (hKc i) hL hcover hi ⟨x, hxS, hxL⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hyL
  have hd : Disjoint (K j) (K i) := hKd j.2
  exact Set.disjoint_left.1 hd hj hyi

/-- The connected component of a point in a finite union of pairwise disjoint closed connected
sets is the set which contains the point. -/
theorem connectedComponentIn_iUnion_eq_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {K : ι → Set X} (hK : ∀ i, IsConnected (K i)) (hKc : ∀ i, IsClosed (K i))
    (hKd : Pairwise (Function.onFun Disjoint K)) {i : ι} {p : X} (hp : p ∈ K i) :
    connectedComponentIn (⋃ i, K i) p = K i := by
  have hpU : p ∈ ⋃ i, K i := mem_iUnion.2 ⟨i, hp⟩
  refine Subset.antisymm ?_ ?_
  · exact isPreconnected_connectedComponentIn.subset_of_subset_iUnion_of_pairwise_disjoint hKc hKd
      (connectedComponentIn_subset _ _) ⟨p, mem_connectedComponentIn hpU, hp⟩
  · exact (hK i).isPreconnected.subset_connectedComponentIn hp (subset_iUnion K i)

/-- A continuous map which carries a finite union of pairwise disjoint closed connected sets
into another one carries each set of the first union into a set of the second. -/
theorem exists_image_subset_of_image_iUnion_subset {ι ι' : Type*} [Finite ι'] {K : ι → Set X}
    {K' : ι' → Set X} (hK : ∀ i, IsConnected (K i)) (hKc' : ∀ i, IsClosed (K' i))
    (hKd' : Pairwise (Function.onFun Disjoint K')) {f : X → X} (hf : Continuous f)
    (h : f '' (⋃ i, K i) ⊆ ⋃ i, K' i) (i : ι) : ∃ j, f '' K i ⊆ K' j := by
  obtain ⟨p, hp⟩ := (hK i).nonempty
  have hsub : f '' K i ⊆ ⋃ j, K' j := (image_mono (subset_iUnion K i)).trans h
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub (mem_image_of_mem f hp))
  have hpre : IsPreconnected (f '' K i) := (hK i).isPreconnected.image f hf.continuousOn
  exact ⟨j, hpre.subset_of_subset_iUnion_of_pairwise_disjoint hKc' hKd' hsub
    ⟨f p, mem_image_of_mem f hp, hj⟩⟩

/-- A homeomorphism which carries a finite union of pairwise disjoint closed connected sets to
another one matches the sets of the first union with the sets of the second. -/
theorem exists_equiv_image_eq_of_image_iUnion {n n' : ℕ} {K : Fin n → Set X}
    {K' : Fin n' → Set X} (hK : ∀ i, IsConnected (K i)) (hKc : ∀ i, IsClosed (K i))
    (hKd : Pairwise (Function.onFun Disjoint K)) (hK' : ∀ i, IsConnected (K' i))
    (hKc' : ∀ i, IsClosed (K' i)) (hKd' : Pairwise (Function.onFun Disjoint K')) (φ : X ≃ₜ X)
    (h : φ '' (⋃ i, K i) = ⋃ i, K' i) : ∃ σ : Fin n ≃ Fin n', ∀ i, φ '' K i = K' (σ i) := by
  have h' : φ.symm '' (⋃ i, K' i) = ⋃ i, K i := by
    rw [← h, ← image_comp, φ.symm_comp_self, image_id]
  choose σ hσ using
    exists_image_subset_of_image_iUnion_subset hK hKc' hKd' φ.continuous h.subset
  choose τ hτ using
    exists_image_subset_of_image_iUnion_subset hK' hKc hKd φ.symm.continuous h'.subset
  -- a point of a set comes back to the same set
  have hτσ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨p, hp⟩ := (hK i).nonempty
    have h1 : φ.symm (φ p) ∈ K (τ (σ i)) :=
      hτ (σ i) (mem_image_of_mem _ (hσ i (mem_image_of_mem _ hp)))
    rw [φ.symm_apply_apply] at h1
    by_contra hne
    have hd : Disjoint (K (τ (σ i))) (K i) := hKd hne
    exact Set.disjoint_left.1 hd h1 hp
  have hστ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨q, hq⟩ := (hK' j).nonempty
    have h1 : φ (φ.symm q) ∈ K' (σ (τ j)) :=
      hσ (τ j) (mem_image_of_mem _ (hτ j (mem_image_of_mem _ hq)))
    rw [φ.apply_symm_apply] at h1
    by_contra hne
    have hd : Disjoint (K' (σ (τ j))) (K' j) := hKd' hne
    exact Set.disjoint_left.1 hd h1 hq
  refine ⟨⟨σ, τ, hτσ, hστ⟩, fun i => Subset.antisymm (hσ i) fun y hy => ?_⟩
  have h1 : φ.symm y ∈ K (τ (σ i)) := hτ (σ i) (mem_image_of_mem _ hy)
  rw [hτσ i] at h1
  exact ⟨φ.symm y, h1, φ.apply_symm_apply y⟩
