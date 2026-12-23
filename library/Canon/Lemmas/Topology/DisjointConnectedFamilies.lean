/-
Finite families of pairwise disjoint closed connected sets with the same union.
-/
import Mathlib.Topology.Connected.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite families of disjoint closed connected sets

Two finite families of pairwise disjoint, closed, connected (hence nonempty) sets with the same
union consist of the same sets; in particular they have the same number of members.

## Main results

* `IsConnected.exists_subset_of_subset_iUnion`: a connected set inside the union of a finite
  family of pairwise disjoint closed sets lies in one member of the family.
* `Nat.card_eq_of_iUnion_eq_iUnion`: two finite families of pairwise disjoint, closed, connected
  sets with the same union have the same number of members.
-/

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A connected set inside the union of a finite family of pairwise disjoint closed sets lies in
one member of the family. -/
theorem IsConnected.exists_subset_of_subset_iUnion {κ : Type*} [Finite κ] {S : Set X}
    (hS : IsConnected S) {G : κ → Set X} (hGc : ∀ k, IsClosed (G k))
    (hGd : Pairwise (Function.onFun Disjoint G)) (h : S ⊆ ⋃ k, G k) : ∃ k, S ⊆ G k := by
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨k₀, hxk⟩ := mem_iUnion.1 (h hx)
  refine ⟨k₀, fun y hy => ?_⟩
  by_contra hyk
  have hB : IsClosed (⋃ k, ⋃ (_ : k ≠ k₀), G k) :=
    isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hGc k
  have hcover : S ⊆ G k₀ ∪ ⋃ k, ⋃ (_ : k ≠ k₀), G k := by
    intro z hz
    obtain ⟨k, hzk⟩ := mem_iUnion.1 (h hz)
    by_cases hk : k = k₀
    · exact Or.inl (hk ▸ hzk)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hzk⟩)
  have hyB : y ∈ ⋃ k, ⋃ (_ : k ≠ k₀), G k := (hcover hy).resolve_left hyk
  obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hS.isPreconnected (G k₀) _ (hGc k₀) hB
    hcover ⟨x, hx, hxk⟩ ⟨y, hy, hyB⟩
  obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hzB
  exact disjoint_left.1 (hGd hk) hzk hzA

/-- Two finite families of pairwise disjoint, closed, connected sets with the same union have the
same number of members. -/
theorem Nat.card_eq_of_iUnion_eq_iUnion {ι κ : Type*} [Finite ι] [Finite κ] {F : ι → Set X}
    {G : κ → Set X} (hF : ∀ i, IsConnected (F i)) (hG : ∀ k, IsConnected (G k))
    (hFc : ∀ i, IsClosed (F i)) (hGc : ∀ k, IsClosed (G k))
    (hFd : Pairwise (Function.onFun Disjoint F)) (hGd : Pairwise (Function.onFun Disjoint G))
    (h : ⋃ i, F i = ⋃ k, G k) : Nat.card ι = Nat.card κ := by
  have hφ : ∀ i, ∃ k, F i ⊆ G k := fun i =>
    (hF i).exists_subset_of_subset_iUnion hGc hGd ((subset_iUnion F i).trans h.subset)
  have hψ : ∀ k, ∃ i, G k ⊆ F i := fun k =>
    (hG k).exists_subset_of_subset_iUnion hFc hFd ((subset_iUnion G k).trans h.superset)
  choose φ hφ using hφ
  choose ψ hψ using hψ
  refine Nat.card_congr ⟨φ, ψ, fun i => ?_, fun k => ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (hF i).nonempty
    exact disjoint_left.1 (hFd hne) (hψ _ (hφ i hx)) hx
  · by_contra hne
    obtain ⟨x, hx⟩ := (hG k).nonempty
    exact disjoint_left.1 (hGd hne) (hφ _ (hψ k hx)) hx
