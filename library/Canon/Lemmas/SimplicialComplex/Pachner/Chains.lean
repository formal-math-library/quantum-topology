/-
Chains of exchanges and renamings of finite complexes.
-/
import Canon.Lemmas.SimplicialComplex.Pachner.Exchange
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Chains of exchanges and renamings

`Pachner.Chain D` relates finite complexes joined by exchanges and renamings of the vertices. For
`D = none` every exchange is allowed, so that this is stellar equivalence; for `D = some d` only
the bistellar moves on `d + 1` vertices are, `d` being the number of vertices of a facet.

* `Pachner.Chain.symm`: chains can be reversed.
* `Pachner.Chain.exists_moves_rename`: the renamings of a chain can be moved to its end.
-/

open Finset

namespace Pachner

variable {V W X : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq X]

/-- The vertices of a complex. -/
def vertexSet (K : Set (Finset V)) : Set V :=
  {x | {x} ∈ K}

omit [DecidableEq V] in
/-- The points of a face are vertices. -/
theorem IsFiniteComplex.subset_vertexSet {K : Set (Finset V)} (hK : IsFiniteComplex K)
    {t : Finset V} (ht : t ∈ K) : (t : Set V) ⊆ vertexSet K :=
  fun _ hx => hK.mem_of_subset ht (singleton_subset_iff.2 hx)

omit [DecidableEq V] in
/-- A finite complex has finitely many vertices. -/
theorem IsFiniteComplex.finite_vertexSet {K : Set (Finset V)} (hK : IsFiniteComplex K) :
    (vertexSet K).Finite := by
  obtain ⟨U, hU⟩ := hK.bounded
  exact U.finite_toSet.subset fun x hx => hU _ hx (mem_singleton_self x)

/-- The image of a complex under a map of the vertices. -/
def rename (f : V → W) (K : Set (Finset V)) : Set (Finset W) :=
  (fun t : Finset V => t.image f) '' K

omit [DecidableEq V] in
/-- Renaming twice is renaming by the composition. -/
theorem rename_rename (f : V → W) (g : W → X) (K : Set (Finset V)) :
    rename g (rename f K) = rename (g ∘ f) K := by
  simp only [rename, Set.image_image, image_image]

/-- Renaming by the identity changes nothing. -/
@[simp]
theorem rename_id (K : Set (Finset V)) : rename id K = K := by
  simp [rename]

omit [DecidableEq V] in
/-- Renamings that agree on the vertices agree. -/
theorem rename_congr {K : Set (Finset V)} (hK : IsFiniteComplex K) {f g : V → W}
    (h : ∀ x ∈ vertexSet K, f x = g x) : rename f K = rename g K :=
  Set.image_congr fun _ ht => image_congr fun _ hx => h _ (hK.subset_vertexSet ht hx)

omit [DecidableEq V] in
/-- Renaming a finite complex gives a finite complex. -/
theorem IsFiniteComplex.rename {K : Set (Finset V)} (hK : IsFiniteComplex K) (f : V → W) :
    IsFiniteComplex (rename f K) where
  empty_mem := ⟨∅, hK.empty_mem, image_empty f⟩
  mem_of_subset := by
    rintro _ u ⟨s, hs, rfl⟩ hu
    obtain ⟨u', hu', rfl⟩ := subset_image_iff.1 hu
    exact ⟨u', hK.mem_of_subset hs hu', rfl⟩
  bounded := by
    obtain ⟨U, hU⟩ := hK.bounded
    refine ⟨U.image f, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact image_subset_image (hU s hs)

section InjOn

variable {U : Set V} {f : V → W}

omit [DecidableEq V] in
/-- Under a map that is one-to-one on `U`, inclusions of subsets of `U` are reflected. -/
theorem image_subset_image_iff_of_injOn (hf : Set.InjOn f U) {s t : Finset V}
    (hs : (s : Set V) ⊆ U) (ht : (t : Set V) ⊆ U) : s.image f ⊆ t.image f ↔ s ⊆ t := by
  rw [← coe_subset, coe_image, coe_image, hf.image_subset_image_iff hs ht, coe_subset]

omit [DecidableEq V] in
/-- Under a map that is one-to-one on the vertices, a set of vertices is a face exactly when its
image is one. -/
theorem image_mem_rename_iff {K : Set (Finset V)} (hf : Set.InjOn f U)
    (hKU : ∀ t ∈ K, (t : Set V) ⊆ U) {t : Finset V} (ht : (t : Set V) ⊆ U) :
    t.image f ∈ rename f K ↔ t ∈ K := by
  refine ⟨?_, fun h => ⟨t, h, rfl⟩⟩
  rintro ⟨s, hs, e⟩
  have h1 := (image_subset_image_iff_of_injOn hf (hKU s hs) ht).1 e.subset
  have h2 := (image_subset_image_iff_of_injOn hf ht (hKU s hs)).1 e.symm.subset
  rwa [h2.antisymm h1]

omit [DecidableEq W] in
/-- The image of the union with a difference, for a map that is one-to-one on `U`. -/
theorem image_union_sdiff [DecidableEq W] (hf : Set.InjOn f U) {A t Q : Finset V}
    (ht : (t : Set V) ⊆ U) (hQ : (Q : Set V) ⊆ U) :
    (A ∪ t \ Q).image f = A.image f ∪ t.image f \ Q.image f := by
  rw [image_union]
  congr 1
  ext y
  simp only [mem_image, mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hxt, hxQ⟩, rfl⟩
    exact ⟨⟨x, hxt, rfl⟩, fun ⟨z, hz, e⟩ => hxQ (hf (hQ hz) (ht hxt) e ▸ hz)⟩
  · rintro ⟨⟨x, hxt, rfl⟩, hn⟩
    exact ⟨x, ⟨hxt, fun hxQ => hn ⟨x, hxQ, rfl⟩⟩, rfl⟩

variable {K : Set (Finset V)} {A Q : Finset V}

/-- An exchange can be renamed. -/
theorem IsExchange.rename (h : IsExchange K A Q) (hf : Set.InjOn f U)
    (hKU : ∀ t ∈ K, (t : Set V) ⊆ U) (hQ : (Q : Set V) ⊆ U) :
    IsExchange (rename f K) (A.image f) (Q.image f) where
  nonempty_left := h.nonempty_left.image f
  nonempty_right := h.nonempty_right.image f
  disjoint := by
    rw [← disjoint_coe, coe_image, coe_image]
    exact (disjoint_coe.2 h.disjoint).image hf (hKU A h.mem) hQ
  mem := ⟨A, h.mem, rfl⟩
  not_mem := fun hm => h.not_mem ((image_mem_rename_iff hf hKU hQ).1 hm)
  union_mem t ht hQt hm := by
    obtain ⟨s, hs, e⟩ := hm
    have hsub : t ⊆ (s ∪ Q).image f := by
      intro y hy
      rw [image_union]
      by_cases hyQ : y ∈ Q.image f
      · exact mem_union_right _ hyQ
      · exact mem_union_left _ (e.symm.subset (mem_union_right _ (mem_sdiff.2 ⟨hy, hyQ⟩)))
    obtain ⟨t', ht', rfl⟩ := subset_image_iff.1 hsub
    have htU : (t' : Set V) ⊆ U :=
      (coe_subset.2 ht').trans (by rw [coe_union]; exact Set.union_subset (hKU s hs) hQ)
    have hm : A ∪ t' \ Q ∈ K := by
      refine (image_mem_rename_iff hf hKU ?_).1 ⟨s, hs, ?_⟩
      · intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact hKU A h.mem hx
        · exact htU (mem_sdiff.1 hx).1
      · rw [image_union_sdiff hf htU hQ]
        exact e
    refine ⟨A ∪ t', h.union_mem t' ?_ (mt (fun hc => image_subset_image hc) hQt) hm,
      image_union ..⟩
    exact disjoint_left.2 fun x hxA hxt =>
      disjoint_left.1 ht (mem_image_of_mem f hxA) (mem_image_of_mem f hxt)

/-- Renaming commutes with exchanges. -/
theorem rename_exchange (hf : Set.InjOn f U) (hKU : ∀ t ∈ K, (t : Set V) ⊆ U)
    (hA : (A : Set V) ⊆ U) (hQ : (Q : Set V) ⊆ U) :
    rename f (exchange K A Q) = exchange (rename f K) (A.image f) (Q.image f) := by
  have key : ∀ t : Finset V, (t : Set V) ⊆ U →
      (t.image f ∈ exchange (rename f K) (A.image f) (Q.image f) ↔ t ∈ exchange K A Q) := by
    intro t ht
    rw [mem_exchange, mem_exchange, image_subset_image_iff_of_injOn hf hA ht,
      ← image_union_sdiff hf ht hQ, image_mem_rename_iff hf hKU ht,
      image_mem_rename_iff hf hKU]
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact hA hx
    · exact ht (mem_sdiff.1 hx).1
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine (key t fun x hx => ?_).2 ht
    by_cases hxQ : x ∈ Q
    · exact hQ hxQ
    rcases ht.2 with h | h
    · exact hKU t h hx
    · exact hKU _ h (mem_union_right _ (mem_sdiff.2 ⟨hx, hxQ⟩))
  · intro hu
    have hex : ∃ t : Finset V, (t : Set V) ⊆ U ∧ t.image f = u := by
      have hsub : (u : Set W) ⊆ f '' U := by
        intro y hy
        by_cases hyQ : y ∈ Q.image f
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hyQ
          exact ⟨x, hQ hx, rfl⟩
        rcases hu.2 with h | h
        · obtain ⟨s, hs, rfl⟩ := h
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          exact ⟨x, hKU s hs hx, rfl⟩
        · obtain ⟨s, hs, e⟩ := h
          have : y ∈ s.image f := e.symm.subset (mem_union_right _ (mem_sdiff.2 ⟨hy, hyQ⟩))
          obtain ⟨x, hx, rfl⟩ := mem_image.1 this
          exact ⟨x, hKU s hs hx, rfl⟩
      exact subset_set_image_iff.1 hsub
    obtain ⟨t, ht, rfl⟩ := hex
    exact ⟨t, (key t ht).1 hu, rfl⟩

end InjOn

/-- The extra conditions on an exchange in a chain: none for stellar equivalence; for bistellar
moves on `d + 1` vertices, that many vertices and nothing else in the link. -/
def IsAdmissible (D : Option ℕ) (K : Set (Finset V)) (A Q : Finset V) : Prop :=
  ∀ d ∈ D, A.card + Q.card = d + 1 ∧
    ∀ w, Disjoint A w → Disjoint Q w → A ∪ w ∈ K → w = ∅

/-- One exchange or renaming. -/
def Step (D : Option ℕ) (K L : Set (Finset V)) : Prop :=
  IsFiniteComplex K ∧ ((∃ A Q, IsExchange K A Q ∧ IsAdmissible D K A Q ∧ L = exchange K A Q) ∨
    ∃ π : Equiv.Perm V, L = rename π K)

/-- A chain of exchanges and renamings. -/
def Chain (D : Option ℕ) (K L : Set (Finset V)) : Prop :=
  Relation.ReflTransGen (Step D) K L

/-- A step ends in a finite complex. -/
theorem Step.isFiniteComplex {D : Option ℕ} {K L : Set (Finset V)} (h : Step D K L) :
    IsFiniteComplex L := by
  obtain ⟨hK, ⟨A, Q, hAQ, -, rfl⟩ | ⟨π, rfl⟩⟩ := h
  · exact hK.exchange hAQ.nonempty_left Q
  · exact hK.rename π

/-- Steps can be reversed. -/
theorem Step.symm {D : Option ℕ} {K L : Set (Finset V)} (h : Step D K L) : Step D L K := by
  refine ⟨h.isFiniteComplex, ?_⟩
  obtain ⟨hK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := h
  · refine Or.inl ⟨Q, A, hAQ.symm hK, fun d hd => ⟨by rw [Nat.add_comm, (hadm d hd).1], ?_⟩,
      (hAQ.exchange_exchange hK).symm⟩
    exact fun w h1 h2 hm =>
      (hadm d hd).2 w h2 h1 ((hAQ.union_mem_exchange_iff_of_disjoint hK h2 h1).1 hm)
  · exact Or.inr ⟨π.symm, by rw [rename_rename, Equiv.symm_comp_self, rename_id]⟩

/-- Chains from a finite complex end in one. -/
theorem Chain.isFiniteComplex {D : Option ℕ} {K L : Set (Finset V)} (h : Chain D K L)
    (hK : IsFiniteComplex K) : IsFiniteComplex L := by
  induction h with
  | refl => exact hK
  | tail _ h _ => exact h.isFiniteComplex

/-- Chains can be reversed. -/
theorem Chain.symm {D : Option ℕ} {K L : Set (Finset V)} (h : Chain D K L) : Chain D L K :=
  have : Std.Symm (Step (V := V) D) := ⟨fun _ _ h => h.symm⟩
  Std.Symm.symm (r := Relation.ReflTransGen (Step D)) _ _ h

/-- Chains compose. -/
theorem Chain.trans {D : Option ℕ} {K L M : Set (Finset V)} (h : Chain D K L) (h' : Chain D L M) :
    Chain D K M :=
  Relation.ReflTransGen.trans h h'

/-- An admissible exchange is a chain. -/
theorem Chain.of_exchange {D : Option ℕ} {K : Set (Finset V)} {A Q : Finset V}
    (hK : IsFiniteComplex K) (h : IsExchange K A Q) (hadm : IsAdmissible D K A Q) :
    Chain D K (exchange K A Q) :=
  .single ⟨hK, Or.inl ⟨A, Q, h, hadm, rfl⟩⟩

/-- A renaming is a chain. -/
theorem Chain.of_rename {D : Option ℕ} {K : Set (Finset V)} (hK : IsFiniteComplex K)
    (π : Equiv.Perm V) : Chain D K (rename π K) :=
  .single ⟨hK, Or.inr ⟨π, rfl⟩⟩

/-- The vertices of `Q` are vertices of the complex unless there is only one. -/
theorem IsExchange.mem_vertexSet {K : Set (Finset V)} {A Q : Finset V} (h : IsExchange K A Q)
    (hK : IsFiniteComplex K) (hQ : 2 ≤ Q.card) {q : V} (hq : q ∈ Q) : q ∈ vertexSet K := by
  have hQq : ¬Q ⊆ {q} := fun hs => by
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  refine hK.mem_of_subset (h.union_mem' (t := {q}) hQq ?_) subset_union_right
  rw [sdiff_eq_empty_iff_subset.2 (singleton_subset_iff.2 hq), union_empty]
  exact h.mem

/-- The renamings of a chain can be moved to its end. -/
theorem Chain.exists_moves_rename {D : Option ℕ} {K L : Set (Finset V)} (h : Chain D K L) :
    ∃ (K' : Set (Finset V)) (π : Equiv.Perm V), Relation.ReflTransGen (fun X Y =>
      IsFiniteComplex X ∧ ∃ A Q, IsExchange X A Q ∧ IsAdmissible D X A Q ∧ Y = exchange X A Q)
      K K' ∧ L = rename π K' := by
  induction h with
  | refl => exact ⟨K, Equiv.refl V, .refl, (rename_id K).symm⟩
  | tail _ hstep ih =>
    obtain ⟨K', π, hmoves, rfl⟩ := ih
    obtain ⟨hπK, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨τ, rfl⟩⟩ := hstep
    · have hinj : Set.InjOn (π.symm : V → V) Set.univ := π.symm.injective.injOn
      have hback : rename π.symm (rename π K') = K' := by
        rw [rename_rename, Equiv.symm_comp_self, rename_id]
      have hU : ∀ t ∈ rename π K', (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
      refine ⟨exchange K' (A.image π.symm) (Q.image π.symm), π, hmoves.tail
        ⟨hback ▸ hπK.rename π.symm, _, _,
          hback ▸ hAQ.rename hinj hU (Set.subset_univ _), fun d hd => ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [card_image_of_injective _ π.symm.injective, card_image_of_injective _ π.symm.injective]
        exact (hadm d hd).1
      · intro w hAw hQw hm
        have hw : (A.image π.symm ∪ w).image π = A ∪ w.image π := by
          rw [image_union, image_image, Equiv.self_comp_symm, image_id]
        have h1 := (hadm d hd).2 (w.image π) ?_ ?_ ⟨_, hm, hw⟩
        · exact image_eq_empty.1 h1
        all_goals
          rw [disjoint_left]
          intro x hx hxw
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hxw
        · exact disjoint_left.1 hAw (mem_image.2 ⟨_, hx, π.symm_apply_apply y⟩) hy
        · exact disjoint_left.1 hQw (mem_image.2 ⟨_, hx, π.symm_apply_apply y⟩) hy
      · rw [rename_exchange (U := Set.univ) π.injective.injOn (fun _ _ => Set.subset_univ _)
          (Set.subset_univ _) (Set.subset_univ _), image_image, image_image,
          Equiv.self_comp_symm, image_id, image_id]
    · exact ⟨K', π.trans τ, hmoves, by rw [rename_rename, Equiv.coe_trans]⟩

end Pachner
