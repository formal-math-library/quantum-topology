import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Complexes of chains

The complex of the finite subsets of a set whose members are pairwise related, with the vertices
named by a function, and its behaviour under unions, cones and joins. For a comparability relation
it is the order complex.
-/

open Set

namespace Canon.Stellar

variable {α β U : Type*} [DecidableEq U] {R : α → α → Prop} {f : α → U} {A B P Q : Set α}

/-- The images under `f` of the finite subsets of `A` with pairwise related members. -/
def chains (R : α → α → Prop) (f : α → U) (A : Set α) : Set (Finset U) :=
  {s | ∃ C : Finset α, ↑C ⊆ A ∧ (C : Set α).Pairwise R ∧ C.image f = s}

theorem chains_mono (h : A ⊆ B) : chains R f A ⊆ chains R f B :=
  fun _ ⟨C, hC, hR, hs⟩ => ⟨C, hC.trans h, hR, hs⟩

theorem empty_mem_chains : ∅ ∈ chains R f A :=
  ⟨∅, by simp, by simp, Finset.image_empty f⟩

theorem singleton_mem_chains {a : α} (ha : a ∈ A) : {f a} ∈ chains R f A :=
  ⟨{a}, by simpa using ha, by simp, Finset.image_singleton f a⟩

theorem chains_empty : chains R f ∅ = {∅} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 empty_mem_chains)
  rintro _ ⟨C, hC, -, rfl⟩
  rw [Finset.coe_eq_empty.1 (subset_empty_iff.1 hC), Finset.image_empty]
  rfl

theorem verts_chains : verts (chains R f A) = f '' A := by
  ext x
  constructor
  · rintro ⟨_, ⟨C, hC, -, rfl⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨a, hC ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨{f a}, singleton_mem_chains ha, Finset.mem_singleton_self _⟩

theorem isComplex_chains (hA : A.Finite) : IsComplex (chains R f A) where
  finite := (Set.Finite.image (fun C => C.image f)
    (hA.toFinset.powerset.finite_toSet)).subset fun _ ⟨C, hC, _, hs⟩ =>
      ⟨C, Finset.mem_powerset.2 fun _ hx => hA.mem_toFinset.2 (hC hx), hs⟩
  empty_mem := empty_mem_chains
  mono {s t} hs hts := by
    classical
    obtain ⟨C, hC, hR, rfl⟩ := hs
    refine ⟨{x ∈ C | f x ∈ t}, fun x hx => hC (Finset.mem_filter.1 hx).1,
      hR.mono fun x hx => (Finset.mem_filter.1 hx).1, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hts hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- A chain of a union lies in one part when the parts' private members are unrelated. -/
theorem chains_union (h : ∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬ R x y) :
    chains R f (A ∪ B) = chains R f A ∪ chains R f B := by
  refine Subset.antisymm ?_
    (union_subset (chains_mono subset_union_left) (chains_mono subset_union_right))
  rintro s ⟨C, hC, hR, rfl⟩
  by_cases hCA : ↑C ⊆ A
  · exact Or.inl ⟨C, hCA, hR, rfl⟩
  · refine Or.inr ⟨C, fun x hx => ?_, hR, rfl⟩
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hCA
    by_contra hxB
    exact h x ((hC hx).resolve_right hxB) hxB y ((hC hy).resolve_left hyA) hyA
      (hR hx hy fun e => hxB (e ▸ (hC hy).resolve_left hyA))

/-- Chains common to two sets are the chains of their intersection. -/
theorem chains_inter (hf : InjOn f (A ∪ B)) :
    chains R f A ∩ chains R f B = chains R f (A ∩ B) := by
  refine Subset.antisymm ?_
    (subset_inter (chains_mono inter_subset_left) (chains_mono inter_subset_right))
  rintro s ⟨⟨C, hC, hR, rfl⟩, C', hC', -, he⟩
  refine ⟨C, fun x hx => ⟨hC hx, ?_⟩, hR, rfl⟩
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem f hx)
  exact hf (Or.inr (hC' hy)) (Or.inl (hC hx)) hyx ▸ hC' hy

/-- The chains of two completely related sets form the join. -/
theorem chains_join (h : ∀ x ∈ A, ∀ y ∈ B, R x y ∧ R y x) :
    chains R f (A ∪ B) = join (chains R f A) (chains R f B) := by
  classical
  ext s
  constructor
  · rintro ⟨C, hC, hR, rfl⟩
    refine ⟨_, ⟨{x ∈ C | x ∈ A}, fun x hx => (Finset.mem_filter.1 hx).2,
      hR.mono fun x hx => (Finset.mem_filter.1 hx).1, rfl⟩, _, ⟨{x ∈ C | x ∉ A},
      fun x hx => (hC (Finset.mem_filter.1 hx).1).resolve_left (Finset.mem_filter.1 hx).2,
      hR.mono fun x hx => (Finset.mem_filter.1 hx).1, rfl⟩, ?_⟩
    change _ ∪ _ = _
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  · rintro ⟨_, ⟨C, hC, hR, rfl⟩, _, ⟨C', hC', hR', rfl⟩, rfl⟩
    refine ⟨C ∪ C', by simpa using ⟨hC.trans subset_union_left, hC'.trans subset_union_right⟩,
      ?_, Finset.image_union _ _⟩
    rw [Finset.coe_union, pairwise_union]
    exact ⟨hR, hR', fun x hx y hy _ => h x (hC hx) y (hC' hy)⟩

theorem chains_singleton (a : α) : chains R f {a} = full {f a} := by
  ext s
  constructor
  · rintro ⟨C, hC, -, rfl⟩ y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_singleton.2 (congrArg f (hC hx))
  · intro hs
    rcases Finset.subset_singleton_iff.1 hs with rfl | rfl
    exacts [empty_mem_chains, singleton_mem_chains rfl]

/-- The chains of a set with a member related to all others form a cone. -/
theorem chains_insert {a : α} (h : ∀ x ∈ A, R a x ∧ R x a) :
    chains R f (insert a A) = join (full {f a}) (chains R f A) := by
  rw [insert_eq, chains_join (fun x hx y hy => by rw [mem_singleton_iff.1 hx]; exact h y hy),
    chains_singleton]

/-- Chains of `A` avoiding the private part of `P` are those outside `P` or inside `Q`. -/
theorem chains_diff (hf : InjOn f A) (hP : P ⊆ A) (hQ : Q ⊆ P)
    (h : ∀ x ∈ A, x ∉ P → ∀ y ∈ P, y ∉ Q → ¬ R x y) :
    {s ∈ chains R f A | s ∉ chains R f P ∨ s ∈ chains R f Q} = chains R f (A \ (P \ Q)) := by
  ext s
  constructor
  · rintro ⟨⟨C, hC, hR, rfl⟩, hs | ⟨C', hC', -, he⟩⟩
    · obtain ⟨x, hx, hxP⟩ := not_subset.1 fun hCP => hs ⟨C, hCP, hR, rfl⟩
      refine ⟨C, fun y hy => ⟨hC hy, fun hyPQ => ?_⟩, hR, rfl⟩
      exact h x (hC hx) hxP y hyPQ.1 hyPQ.2 (hR hx hy fun e => hxP (e ▸ hyPQ.1))
    · refine ⟨C, fun y hy => ⟨hC hy, fun hyPQ => hyPQ.2 ?_⟩, hR, rfl⟩
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem f hy)
      exact hf (hP (hQ (hC' hz))) (hC hy) hzy ▸ hC' hz
  · rintro ⟨C, hC, hR, rfl⟩
    refine ⟨⟨C, hC.trans sdiff_subset, hR, rfl⟩, or_iff_not_imp_left.2 fun hs => ?_⟩
    obtain ⟨C', hC', -, he⟩ := not_not.1 hs
    refine ⟨C, fun y hy => ?_, hR, rfl⟩
    by_contra hyQ
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem f hy)
    exact (hC hy).2 ⟨hf (hP (hC' hz)) (hC hy).1 hzy ▸ hC' hz, hyQ⟩

/-- A subchain in `P` of a chain leaving `P` lies in `Q`. -/
theorem chains_subchain (hf : InjOn f A) (hP : P ⊆ A)
    (h : ∀ x ∈ A, x ∉ P → ∀ y ∈ P, y ∉ Q → ¬ R x y) {s t : Finset U}
    (hs : s ∈ chains R f A) (hsP : s ∉ chains R f P) (hts : t ⊆ s) (ht : t ∈ chains R f P) :
    t ∈ chains R f Q := by
  obtain ⟨C, hC, hR, rfl⟩ := hs
  obtain ⟨C', hC', hR', rfl⟩ := ht
  obtain ⟨x, hx, hxP⟩ := not_subset.1 fun hCP => hsP ⟨C, hCP, hR, rfl⟩
  refine ⟨C', fun y hy => ?_, hR', rfl⟩
  by_contra hyQ
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 (hts (Finset.mem_image_of_mem f hy))
  have hzy := hf (hC hz) (hP (hC' hy)) hzy
  exact h x (hC hx) hxP y (hC' hy) hyQ (hR hx (hzy ▸ hz) fun e => hxP (e ▸ hC' hy))

/-- Transporting chains along a map preserving and reflecting the relation. -/
theorem chains_image {R' : β → β → Prop} {e : β → α} {f : α → U} {A : Set β}
    (he : InjOn e A) (h : ∀ x ∈ A, ∀ y ∈ A, (R (e x) (e y) ↔ R' x y)) :
    chains R f (e '' A) = chains R' (f ∘ e) A := by
  classical
  ext s
  constructor
  · rintro ⟨C, hC, hR, rfl⟩
    obtain ⟨D, hD, rfl⟩ := Finset.subset_set_image_iff.1 hC
    refine ⟨D, hD, fun x hx y hy hxy => ?_, (Finset.image_image).symm⟩
    exact (h x (hD hx) y (hD hy)).1 (hR (Finset.mem_image_of_mem e hx)
      (Finset.mem_image_of_mem e hy) fun e' => hxy (he (hD hx) (hD hy) e'))
  · rintro ⟨D, hD, hR, rfl⟩
    refine ⟨D.image e, by simpa using image_mono hD, ?_, Finset.image_image⟩
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (h x (hD hx) y (hD hy)).2 (hR hx hy fun e' => hne (congrArg e e'))

/-- Relabelling the vertices of a chain complex. -/
theorem image_chains {U' : Type*} [DecidableEq U'] {g : U → U'} :
    Finset.image g '' chains R f A = chains R (g ∘ f) A := by
  classical
  ext s
  constructor
  · rintro ⟨_, ⟨C, hC, hR, rfl⟩, rfl⟩
    exact ⟨C, hC, hR, Finset.image_image.symm⟩
  · rintro ⟨C, hC, hR, rfl⟩
    exact ⟨_, ⟨C, hC, hR, rfl⟩, Finset.image_image⟩

end Canon.Stellar
