/-
Finitely many two-sided separating sets between two points form a chain.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Chains of separating sets

In a connected, locally connected space let finitely many disjoint closed connected sets be given,
each two-sided: near it there are only its two sides, connected sets, one in the component of a
point `u` of its complement and none of whose components contains a second point `v` as well.
Then the sets are linearly ordered from `u` to `v`, and the component of their common complement
behind each of them reaches the front side of the next.

## Main results

* `exists_separating_chain`: the chain.
-/

open Set Filter Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

private theorem closure_component_inter_compl [LocallyConnectedSpace X] {F : Set X}
    (hF : IsClosed F) (a : X) :
    closure (connectedComponentIn Fᶜ a) ∩ Fᶜ ⊆ connectedComponentIn Fᶜ a := by
  rintro q ⟨hq, hqF⟩
  obtain ⟨y, hy, hya⟩ := mem_closure_iff.1 hq _ (hF.isOpen_compl.connectedComponentIn)
    (mem_connectedComponentIn hqF)
  rw [connectedComponentIn_eq hya, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hqF

private theorem closure_component_meets [LocallyConnectedSpace X] [PreconnectedSpace X]
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) {a : X} (ha : a ∉ F) :
    (closure (connectedComponentIn Fᶜ a) ∩ F).Nonempty := by
  by_contra h
  obtain ⟨b, hb⟩ := hne
  have hsub := isPreconnected_univ.subset_of_closure_inter_subset
    (hF.isOpen_compl.connectedComponentIn (x := a))
    ⟨a, mem_univ _, mem_connectedComponentIn ha⟩
    (fun q hq => closure_component_inter_compl hF a
      ⟨hq.1, fun hqF => h ⟨q, hq.1, hqF⟩⟩) (mem_univ b)
  exact connectedComponentIn_subset _ _ hsub hb

/-- **Two-sided sets that separate two points form a chain:** `K j` are disjoint closed connected
sets with connected sides `P j`, `N j`, of which `P j` lies in the component of `u` in the
complement of `K j`, a component without `v`.  Then they are ordered from `u` to `v`, and in the
complement of all of them `u` reaches the first `P`, each `N` the next `P` and the last `N` `v`. -/
theorem exists_separating_chain [LocallyConnectedSpace X] [PreconnectedSpace X]
    {ι : Type*} [Finite ι] {n : ℕ} (hcard : Nat.card ι = n + 1) {K P N : ι → Set X}
    (hK : ∀ j, IsClosed (K j)) (hKc : ∀ j, IsPreconnected (K j))
    (hd : Pairwise fun j k => Disjoint (K j) (K k))
    (hP : ∀ j, IsPreconnected (P j)) (hPK : ∀ j, P j ⊆ (⋃ k, K k)ᶜ)
    (hN : ∀ j, IsPreconnected (N j)) (hNK : ∀ j, N j ⊆ (⋃ k, K k)ᶜ)
    (hnhds : ∀ j, ∀ q ∈ K j, K j ∪ P j ∪ N j ∈ 𝓝 q)
    (hclP : ∀ j, (K j ∩ closure (P j)).Nonempty) (hclN : ∀ j, (K j ∩ closure (N j)).Nonempty)
    {u v : X} (hu : u ∉ ⋃ k, K k) (hv : v ∉ ⋃ k, K k)
    (hPu : ∀ j, P j ⊆ connectedComponentIn (K j)ᶜ u)
    (hsep : ∀ j, v ∉ connectedComponentIn (K j)ᶜ u) :
    ∃ e : Fin (n + 1) → ι, Bijective e ∧
      P (e 0) ⊆ connectedComponentIn (⋃ k, K k)ᶜ u ∧
      (∀ j : Fin n, ∀ a ∈ N (e j.castSucc),
        P (e j.succ) ⊆ connectedComponentIn (⋃ k, K k)ᶜ a) ∧
      N (e (Fin.last n)) ⊆ connectedComponentIn (⋃ k, K k)ᶜ v := by
  have := Fintype.ofFinite ι
  set U := ⋃ k, K k with hU
  have hUc : IsClosed U := isClosed_iUnion_of_finite hK
  have hUj : ∀ j, Uᶜ ⊆ (K j)ᶜ := fun j => compl_subset_compl.2 (subset_iUnion K j)
  have huj : ∀ j, u ∈ (K j)ᶜ := fun j => hUj j hu
  have hvj : ∀ j, v ∈ (K j)ᶜ := fun j => hUj j hv
  set D : ι → Set X := fun j => connectedComponentIn (K j)ᶜ u with hD
  set E : ι → Set X := fun j => connectedComponentIn (K j)ᶜ v with hE
  have hDE : ∀ j x, x ∈ D j → x ∉ E j := fun j x hx hx' => hsep j (by
    rw [connectedComponentIn_eq hx, ← connectedComponentIn_eq hx']
    exact mem_connectedComponentIn (hvj j))
  have hne : ∀ j, (K j).Nonempty := fun j => (hclP j).mono inter_subset_left
  have hPne : ∀ j, (P j).Nonempty := fun j =>
    closure_nonempty_iff.1 ((hclP j).mono inter_subset_right)
  have hNne : ∀ j, (N j).Nonempty := fun j =>
    closure_nonempty_iff.1 ((hclN j).mono inter_subset_right)
  -- a component of a complement that comes close to a set contains one of its sides
  have side : ∀ (F : Set X) (a : X) (j : ι), U ⊇ F → K j ⊆ F →
      (closure (connectedComponentIn Fᶜ a) ∩ K j).Nonempty →
      P j ⊆ connectedComponentIn Fᶜ a ∨ N j ⊆ connectedComponentIn Fᶜ a := by
    rintro F a j hFU hjF ⟨q, hq, hqj⟩
    obtain ⟨y, hy, hya⟩ := mem_closure_iff_nhds.1 hq _ (hnhds j q hqj)
    rw [connectedComponentIn_eq hya]
    rcases hy with (hy | hy) | hy
    · exact absurd (hjF hy) (connectedComponentIn_subset _ _ hya)
    · exact Or.inl ((hP j).subset_connectedComponentIn hy
        ((hPK j).trans (compl_subset_compl.2 hFU)))
    · exact Or.inr ((hN j).subset_connectedComponentIn hy
        ((hNK j).trans (compl_subset_compl.2 hFU)))
  have hNv : ∀ j, N j ⊆ E j := fun j => by
    rcases side (K j) v j (subset_iUnion K j) subset_rfl
      (closure_component_meets (hK j) (hne j) (hvj j)) with h | h
    · obtain ⟨y, hy⟩ := hPne j
      exact absurd (h hy) (hDE j y (hPu j hy))
    · exact h
  have dich : ∀ j x, x ∉ K j → x ∈ D j ∨ x ∈ E j := fun j x hx => by
    rcases side (K j) x j (subset_iUnion K j) subset_rfl
      (closure_component_meets (hK j) (hne j) hx) with h | h
    · obtain ⟨y, hy⟩ := hPne j
      left
      simp only [hD]; rw [connectedComponentIn_eq (hPu j hy), ← connectedComponentIn_eq (h hy)]
      exact mem_connectedComponentIn hx
    · obtain ⟨y, hy⟩ := hNne j
      right
      simp only [hE]; rw [connectedComponentIn_eq (hNv j hy), ← connectedComponentIn_eq (h hy)]
      exact mem_connectedComponentIn hx
  -- of another set all is on one side, and so are its two sides
  have hKsub : ∀ {j k}, j ≠ k → K k ⊆ (K j)ᶜ := fun {j k} h =>
    subset_compl_iff_disjoint_left.2 (hd h)
  have tot : ∀ {j k}, j ≠ k → K k ⊆ D j ∨ K k ⊆ E j := fun {j k} h => by
    obtain ⟨q, hq⟩ := hne k
    rcases dich j q (hKsub h hq) with h' | h'
    · left
      simp only [hD]; rw [connectedComponentIn_eq h']
      exact (hKc k).subset_connectedComponentIn hq (hKsub h)
    · right
      simp only [hE]; rw [connectedComponentIn_eq h']
      exact (hKc k).subset_connectedComponentIn hq (hKsub h)
  have near : ∀ (j k : ι) (a : X) (B : Set X), IsPreconnected B → B ⊆ Uᶜ →
      (K k ∩ closure B).Nonempty → K k ⊆ connectedComponentIn (K j)ᶜ a →
      B ⊆ connectedComponentIn (K j)ᶜ a := fun j k a B hB hBU ⟨q, hqk, hqB⟩ hsub => by
    obtain ⟨y, hy, hyB⟩ :=
      mem_closure_iff.1 hqB _ (hK j).isOpen_compl.connectedComponentIn (hsub hqk)
    rw [connectedComponentIn_eq hy]
    exact hB.subset_connectedComponentIn hyB (hBU.trans (hUj j))
  have union : ∀ (k : ι) (a : X) (B : Set X), (K k ∩ closure B).Nonempty →
      B ⊆ connectedComponentIn (K k)ᶜ a →
      IsPreconnected (connectedComponentIn (K k)ᶜ a ∪ K k) := fun k a B ⟨q, hqk, hqB⟩ hB => by
    have h1 : IsPreconnected (connectedComponentIn (K k)ᶜ a ∪ {q}) :=
      isPreconnected_connectedComponentIn.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 (closure_mono hB hqB)))
    have h2 := h1.union q (Or.inr rfl) hqk (hKc k)
    rwa [union_assoc, singleton_union, insert_eq_of_mem hqk] at h2
  have below : ∀ {j k}, j ≠ k → K k ⊆ D j → K j ⊆ E k ∧ D k ⊆ D j := fun {j k} h hk => by
    have h1 : E j ∪ K j ⊆ E k := (union j v _ (hclN j) (hNv j)).subset_connectedComponentIn
      (Or.inl (mem_connectedComponentIn (hvj j))) (union_subset
        (fun x hx hxk => hDE j x (hk hxk) hx) (hKsub h.symm))
    refine ⟨subset_union_right.trans h1, ?_⟩
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (huj k))
      fun x hx hxj => hDE k x hx (h1 (Or.inr hxj))
  have above : ∀ {j k}, j ≠ k → K k ⊆ E j → K j ⊆ D k := fun {j k} h hk =>
    subset_union_right.trans ((union j u _ (hclP j) (hPu j)).subset_connectedComponentIn
      (Or.inl (mem_connectedComponentIn (huj j))) (union_subset
        (fun x hx hxk => hDE j x hx (hk hxk)) (hKsub h.symm)))
  -- the number of sets in front orders them
  have hself : ∀ j, ¬K j ⊆ D j := fun j h => by
    obtain ⟨q, hq⟩ := hne j
    exact connectedComponentIn_subset _ _ (h hq) hq
  let rank : ι → Fin (n + 1) := fun j => ⟨{k | K k ⊆ D j}.ncard, by
    rw [← hcard, ← ncard_univ]
    exact ncard_lt_ncard (ssubset_univ_iff.2 fun h => hself j (by
      have := mem_univ j; rwa [← h] at this))⟩
  have hlt : ∀ {j k}, K j ⊆ D k → rank j < rank k := fun {j k} h => by
    refine ncard_lt_ncard ?_
    rw [ssubset_iff_of_subset]
    · exact ⟨j, h, hself j⟩
    · intro m (hm : K m ⊆ D j)
      exact hm.trans (below (fun e => hself k (by subst e; exact h)) h).2
  have hinj : Injective rank := fun j k h => by_contra fun hjk => by
    rcases tot hjk with h' | h'
    · exact (hlt h').ne h.symm
    · exact (hlt (above hjk h')).ne h
  have hbij : Bijective rank := (Fintype.bijective_iff_injective_and_card rank).2
    ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  set e := (Equiv.ofBijective rank hbij).symm
  have hre : ∀ a, rank (e a) = a := (Equiv.ofBijective rank hbij).apply_symm_apply
  have ordD : ∀ {a b}, a < b → K (e a) ⊆ D (e b) := fun {a b} h => by
    rcases tot (e.injective.ne h.ne') with h' | h'
    · exact h'
    · have := hlt (above (e.injective.ne h.ne') h')
      rw [hre, hre] at this
      exact absurd this h.not_gt
  have ordE : ∀ {a b}, a < b → K (e b) ⊆ E (e a) := fun {a b} h =>
    (below (e.injective.ne h.ne') (ordD h)).1
  have compU : ∀ a, a ∉ U → ∀ j, connectedComponentIn Uᶜ a ⊆ connectedComponentIn (K j)ᶜ a :=
    fun a _ j => connectedComponentIn_mono _ (hUj j)
  have meets : ∀ a, a ∉ U → ∃ b, (closure (connectedComponentIn Uᶜ a) ∩ K b).Nonempty :=
    fun a ha => by
      obtain ⟨q, hq, hqU⟩ :=
        closure_component_meets hUc ((hne (e 0)).mono (subset_iUnion K _)) ha
      obtain ⟨b, hb⟩ := mem_iUnion.1 hqU
      exact ⟨b, q, hq, hb⟩
  have pick : ∀ a b, P b ⊆ connectedComponentIn Uᶜ a ∨ N b ⊆ connectedComponentIn Uᶜ a →
      ∀ j, ∀ c, K b ⊆ connectedComponentIn (K j)ᶜ c →
        (connectedComponentIn Uᶜ a ∩ connectedComponentIn (K j)ᶜ c).Nonempty := by
    rintro a b (h | h) j c hsub
    · obtain ⟨y, hy⟩ := hPne b
      exact ⟨y, h hy, near j b c _ (hP b) (hPK b) (hclP b) hsub hy⟩
    · obtain ⟨y, hy⟩ := hNne b
      exact ⟨y, h hy, near j b c _ (hN b) (hNK b) (hclN b) hsub hy⟩
  refine ⟨e, e.bijective, ?_, fun i a ha => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := meets u hu
    have hs := side U u b subset_rfl (subset_iUnion K b) hb
    obtain rfl : e 0 = b := by
      by_contra hne'
      obtain ⟨c, rfl⟩ := e.surjective b
      have h0 : (0 : Fin (n + 1)) < c :=
        (Fin.zero_le c).lt_of_ne fun h => hne' (by rw [h])
      obtain ⟨y, hy, hy'⟩ := pick u _ hs (e 0) v (ordE h0)
      exact hDE _ y (compU u hu _ hy) hy'
    refine hs.resolve_right fun h => ?_
    obtain ⟨y, hy⟩ := hNne (e 0)
    exact hDE _ y (compU u hu _ (h hy)) (hNv _ hy)
  · set C := e i.castSucc
    have haU : a ∉ U := hNK C ha
    have haE : E C = connectedComponentIn (K C)ᶜ a := connectedComponentIn_eq (hNv C ha)
    have hnext : K C ⊆ D (e i.succ) := ordD i.castSucc_lt_succ
    have haD : D (e i.succ) = connectedComponentIn (K (e i.succ))ᶜ a :=
      connectedComponentIn_eq (near _ C u _ (hN C) (hNK C) (hclN C) hnext ha)
    obtain ⟨b, hbC, hb⟩ : ∃ b, b ≠ C ∧
        (closure (connectedComponentIn Uᶜ a) ∩ K b).Nonempty := by
      by_contra hall
      push Not at hall
      have hsub : E C ⊆ connectedComponentIn Uᶜ a := by
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          hUc.isOpen_compl.connectedComponentIn
          ⟨a, hNv C ha, mem_connectedComponentIn haU⟩ fun q hq => ?_
        by_cases hqU : q ∈ U
        · obtain ⟨b, hqb⟩ := mem_iUnion.1 hqU
          by_cases hbC : b = C
          · exact absurd (hbC ▸ hqb) (connectedComponentIn_subset _ _ hq.2)
          · exact absurd ⟨q, hq.1, hqb⟩ (not_nonempty_iff_eq_empty.2 (hall b hbC))
        · exact closure_component_inter_compl hUc a ⟨hq.1, hqU⟩
      obtain ⟨q, hq⟩ := hne (e i.succ)
      exact connectedComponentIn_subset _ _ (hsub (ordE i.castSucc_lt_succ hq))
        (mem_iUnion.2 ⟨_, hq⟩)
    have hs := side U a b subset_rfl (subset_iUnion K b) hb
    obtain ⟨c, rfl⟩ := e.surjective b
    obtain rfl : i.succ = c := by
      rcases lt_trichotomy c i.castSucc with h | h | h
      · obtain ⟨y, hy, hy'⟩ := pick a _ hs C u (ordD h)
        exact absurd (haE ▸ compU a haU C hy) (hDE _ y hy')
      · exact absurd (congrArg e h) hbC
      · refine (Fin.castSucc_lt_iff_succ_le.1 h).eq_or_lt.resolve_right fun h' => ?_
        obtain ⟨y, hy, hy'⟩ := pick a _ hs (e i.succ) v (ordE h')
        exact hDE _ y (haD ▸ compU a haU _ hy) hy'
    refine hs.resolve_right fun h => ?_
    obtain ⟨y, hy⟩ := hNne (e i.succ)
    exact hDE _ y (haD ▸ compU a haU _ (h hy)) (hNv _ hy)
  · obtain ⟨b, hb⟩ := meets v hv
    have hs := side U v b subset_rfl (subset_iUnion K b) hb
    obtain rfl : e (Fin.last n) = b := by
      by_contra hne'
      obtain ⟨c, rfl⟩ := e.surjective b
      have h0 : c < Fin.last n := (Fin.le_last c).lt_of_ne fun h => hne' (by rw [h])
      obtain ⟨y, hy, hy'⟩ := pick v _ hs (e (Fin.last n)) u (ordD h0)
      exact hDE _ y hy' (compU v hv _ hy)
    refine hs.resolve_left fun h => ?_
    obtain ⟨y, hy⟩ := hPne (e (Fin.last n))
    exact hDE _ y (hPu _ hy) (compU v hv _ (h hy))
