import Canon.Lemmas.Topology.CompactlyNull
import Mathlib.Topology.PartitionOfUnity

/-!
# Covers in three strata and weights subordinate to them

A cover in three strata consists of compactly null open sets of rank `0`, `1`, `2`: those of rank
`0` are disjoint, those of one positive rank meet only inside lower ranks, and a set of lower rank
that meets one of higher rank lies in it. A map of a compact space has weights subordinate to the
cover, of which at most one of each rank is positive at a point, those along a flag.

* `StrataCover`: the covers.
* `StrataCover.Weights`, `StrataCover.exists_weights`: the weights.
-/

open Set Topology

/-- A cover by compactly null open sets in three ranks. -/
structure StrataCover (X : Type*) [TopologicalSpace X] (P₀ P₁ P₂ : Type*) where
  /-- The sets of rank `0`. -/
  V₀ : P₀ → Set X
  /-- The sets of rank `1`. -/
  V₁ : P₁ → Set X
  /-- The sets of rank `2`. -/
  V₂ : P₂ → Set X
  /-- The incidence of ranks `0` and `1`. -/
  r₀₁ : P₀ → P₁ → Prop
  /-- The incidence of ranks `0` and `2`. -/
  r₀₂ : P₀ → P₂ → Prop
  /-- The incidence of ranks `1` and `2`. -/
  r₁₂ : P₁ → P₂ → Prop
  isOpen₀ : ∀ g, IsOpen (V₀ g)
  isOpen₁ : ∀ L, IsOpen (V₁ L)
  isOpen₂ : ∀ c, IsOpen (V₂ c)
  null₀ : ∀ g, IsCompactlyNull (V₀ g)
  null₁ : ∀ L, IsCompactlyNull (V₁ L)
  null₂ : ∀ c, IsCompactlyNull (V₂ c)
  cover : ∀ x, (∃ g, x ∈ V₀ g) ∨ (∃ L, x ∈ V₁ L) ∨ ∃ c, x ∈ V₂ c
  disjoint₀ : ∀ g g' x, x ∈ V₀ g → x ∈ V₀ g' → g = g'
  meet₁ : ∀ L L' x, x ∈ V₁ L → x ∈ V₁ L' → L ≠ L' → ∃ g, x ∈ V₀ g
  meet₂ : ∀ c c' x, x ∈ V₂ c → x ∈ V₂ c' → c ≠ c' → (∃ g, x ∈ V₀ g) ∨ ∃ L, x ∈ V₁ L
  mem₀₁ : ∀ g L x, x ∈ V₀ g → x ∈ V₁ L → r₀₁ g L
  mem₀₂ : ∀ g c x, x ∈ V₀ g → x ∈ V₂ c → r₀₂ g c
  mem₁₂ : ∀ L c x, x ∈ V₁ L → x ∈ V₂ c → (∀ g, x ∉ V₀ g) → r₁₂ L c
  subset₀₁ : ∀ g L, r₀₁ g L → V₀ g ⊆ V₁ L
  subset₀₂ : ∀ g c, r₀₂ g c → V₀ g ⊆ V₂ c
  subset₁₂ : ∀ L c, r₁₂ L c → V₁ L ⊆ V₂ c

namespace StrataCover

variable {X : Type*} [TopologicalSpace X] {P₀ P₁ P₂ : Type*} (𝒱 : StrataCover X P₀ P₁ P₂)

/-- Weights of a map subordinate to the cover. -/
structure Weights {K : Type} [TopologicalSpace K] (f : C(K, X)) where
  /-- The number of sets of rank `0` used. -/
  n₀ : ℕ
  /-- The number of sets of rank `1` used. -/
  n₁ : ℕ
  /-- The number of sets of rank `2` used. -/
  n₂ : ℕ
  /-- The sets of rank `0` used. -/
  idx₀ : Fin n₀ → P₀
  /-- The sets of rank `1` used. -/
  idx₁ : Fin n₁ → P₁
  /-- The sets of rank `2` used. -/
  idx₂ : Fin n₂ → P₂
  /-- The weights of rank `0`. -/
  w₀ : Fin n₀ → C(K, ℝ)
  /-- The weights of rank `1`. -/
  w₁ : Fin n₁ → C(K, ℝ)
  /-- The weights of rank `2`. -/
  w₂ : Fin n₂ → C(K, ℝ)
  injective₀ : Function.Injective idx₀
  injective₁ : Function.Injective idx₁
  injective₂ : Function.Injective idx₂
  nonneg₀ : ∀ i k, 0 ≤ w₀ i k
  nonneg₁ : ∀ i k, 0 ≤ w₁ i k
  nonneg₂ : ∀ i k, 0 ≤ w₂ i k
  sum_eq_one : ∀ k, ∑ i, w₀ i k + ∑ i, w₁ i k + ∑ i, w₂ i k = 1
  mem₀ : ∀ i k, w₀ i k ≠ 0 → f k ∈ 𝒱.V₀ (idx₀ i)
  mem₁ : ∀ i k, w₁ i k ≠ 0 → f k ∈ 𝒱.V₁ (idx₁ i)
  mem₂ : ∀ i k, w₂ i k ≠ 0 → f k ∈ 𝒱.V₂ (idx₂ i)
  unique₀ : ∀ i j k, w₀ i k ≠ 0 → w₀ j k ≠ 0 → i = j
  unique₁ : ∀ i j k, w₁ i k ≠ 0 → w₁ j k ≠ 0 → i = j
  unique₂ : ∀ i j k, w₂ i k ≠ 0 → w₂ j k ≠ 0 → i = j
  flag : ∀ i j k, w₁ i k ≠ 0 → w₂ j k ≠ 0 → 𝒱.r₁₂ (idx₁ i) (idx₂ j)

/-- Disjoint closed sets in open sets have open neighbourhoods with disjoint closures there. -/
theorem exists_disjoint_nhds {K ι : Type*} [TopologicalSpace K] [NormalSpace K] (s : Finset ι)
    (A U : ι → Set K) (hA : ∀ i ∈ s, IsClosed (A i)) (hU : ∀ i ∈ s, IsOpen (U i))
    (hAU : ∀ i ∈ s, A i ⊆ U i) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    ∃ O : ι → Set K, (∀ i ∈ s, IsOpen (O i) ∧ A i ⊆ O i ∧ closure (O i) ⊆ U i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (closure (O i)) (closure (O j)) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | insert a s has ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hA hU hAU hd
    have hcl : IsClosed (⋃ j ∈ s, A j) := isClosed_biUnion_finset hA.2
    have hsub : A a ⊆ U a ∩ (⋃ j ∈ s, A j)ᶜ := fun x hx => ⟨hAU.1 hx, fun hx' => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx'
      exact Set.disjoint_left.1 (hd.1.2 j hj fun h => has (h ▸ hj)) hx hxj⟩
    obtain ⟨Oa, hOa, hAOa, hclOa⟩ :=
      normal_exists_closure_subset hA.1 (hU.1.inter hcl.isOpen_compl) hsub
    obtain ⟨O, hO, hOd⟩ := ih (fun j => U j ∩ (closure Oa)ᶜ) hA.2
      (fun j hj => (hU.2 j hj).inter isClosed_closure.isOpen_compl)
      (fun j hj x hx => ⟨hAU.2 j hj hx, fun h => (hclOa h).2 (mem_biUnion hj hx)⟩)
      fun i hi j hj => (hd.2 i hi).2 j hj
    refine ⟨Function.update O a Oa, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hOa, hAOa, hclOa.trans inter_subset_left⟩
      · rw [Function.update_of_ne fun h : i = a => has (h ▸ hi)]
        exact ⟨(hO i hi).1, (hO i hi).2.1, (hO i hi).2.2.trans inter_subset_left⟩
    · have key : ∀ j ∈ s, Disjoint (closure Oa) (closure (O j)) := fun j hj =>
        disjoint_left.2 fun x hx hx' => ((hO j hj).2.2 hx').2 hx
      have hne : ∀ i ∈ s, i ≠ a := fun i hi h => has (h ▸ hi)
      rcases Finset.mem_insert.1 hi with hia | hi' <;> rcases Finset.mem_insert.1 hj with hja | hj'
      · exact absurd (hia.trans hja.symm) hij
      · rw [hia, Function.update_self, Function.update_of_ne (hne j hj')]
        exact key j hj'
      · rw [hja, Function.update_self, Function.update_of_ne (hne i hi')]
        exact (key i hi').symm
      · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
        exact hOd i hi' j hj' hij

/-- A compact set covered by open sets that are disjoint on it meets only finitely many, and has
neighbourhoods of its parts with disjoint closures there. -/
theorem exists_finite_nhds {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {D : Set K} (hD : IsClosed D) (W U : ι → Set K) (hW : ∀ i, IsOpen (W i))
    (hU : ∀ i, IsOpen (U i)) (hcov : D ⊆ ⋃ i, W i) (hWU : ∀ i, D ∩ W i ⊆ U i)
    (hdisj : ∀ i j, ∀ x ∈ D, x ∈ W i → x ∈ W j → i = j) :
    ∃ (t : Finset ι) (O : ι → Set K), (∀ i ∈ t, IsOpen (O i) ∧ closure (O i) ⊆ U i) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (closure (O i)) (closure (O j))) ∧
      D ⊆ ⋃ i ∈ t, O i := by
  classical
  obtain ⟨t, ht⟩ := hD.isCompact.elim_finite_subcover W hW hcov
  let A : ι → Set K := fun i => D \ ⋃ j ∈ t.erase i, W j
  have hAW : ∀ i ∈ t, A i ⊆ W i := fun i _ x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (ht hx.1)
    by_cases hji : j = i
    · exact hji ▸ hxj
    · exact absurd (mem_biUnion (Finset.mem_erase.2 ⟨hji, hj⟩) hxj) hx.2
  obtain ⟨O, hO, hOd⟩ := exists_disjoint_nhds t A U
    (fun i _ => hD.inter (isOpen_biUnion fun j _ => hW j).isClosed_compl) (fun i _ => hU i)
    (fun i hi x hx => hWU i ⟨hx.1, hAW i hi hx⟩)
    fun i hi j hj hij => disjoint_left.2 fun x hx hx' =>
      hij (hdisj i j x hx.1 (hAW i hi hx) (hAW j hj hx'))
  refine ⟨t, O, fun i hi => ⟨(hO i hi).1, (hO i hi).2.2⟩, hOd, fun x hx => ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
  refine mem_biUnion hi ((hO i hi).2.1 ⟨hx, fun h => ?_⟩)
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
  exact (Finset.mem_erase.1 hj).1 (hdisj j i x hx hxj hxi)

/-- Weights subordinate to a cover in three strata exist: choose neighbourhoods of the strata from
the top rank down, keeping flags. -/
theorem exists_weights {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] (f : C(K, X)) :
    Nonempty (𝒱.Weights f) := by
  classical
  let Z₀ : Set K := ⋃ g, f ⁻¹' 𝒱.V₀ g
  let Z₁ : Set K := ⋃ L, f ⁻¹' 𝒱.V₁ L
  have hZ₀ : IsOpen Z₀ := isOpen_iUnion fun g => (𝒱.isOpen₀ g).preimage f.continuous
  have hZ₁ : IsOpen Z₁ := isOpen_iUnion fun L => (𝒱.isOpen₁ L).preimage f.continuous
  obtain ⟨t₂, O₂, hO₂, hd₂, hc₂⟩ := exists_finite_nhds (hZ₀.union hZ₁).isClosed_compl
    (fun c => f ⁻¹' 𝒱.V₂ c) (fun c => f ⁻¹' 𝒱.V₂ c)
    (fun c => (𝒱.isOpen₂ c).preimage f.continuous) (fun c => (𝒱.isOpen₂ c).preimage f.continuous)
    (fun x hx => by
      simp only [mem_compl_iff, mem_union, not_or, Z₀, Z₁, mem_iUnion, mem_preimage,
        not_exists] at hx
      obtain ⟨g, hg⟩ | ⟨L, hL⟩ | ⟨c, hc⟩ := 𝒱.cover (f x)
      · exact absurd hg (hx.1 g)
      · exact absurd hL (hx.2 L)
      · exact mem_iUnion.2 ⟨c, hc⟩)
    (fun c => inter_subset_right) fun c c' x hx hc hc' => by
      by_contra hne
      simp only [mem_compl_iff, mem_union, not_or, Z₀, Z₁, mem_iUnion, mem_preimage,
        not_exists] at hx
      obtain ⟨g, hg⟩ | ⟨L, hL⟩ := 𝒱.meet₂ c c' _ hc hc' hne
      exacts [hx.1 g hg, hx.2 L hL]
  let Y₂ : Set K := ⋃ c ∈ t₂, O₂ c
  have hY₂ : IsOpen Y₂ := isOpen_biUnion fun c hc => (hO₂ c hc).1
  let U₁ : P₁ → Set K := fun L =>
    f ⁻¹' 𝒱.V₁ L ∩ (⋃ c ∈ t₂.filter (fun c => ¬ 𝒱.r₁₂ L c), closure (O₂ c))ᶜ
  obtain ⟨t₁, O₁, hO₁, hd₁, hc₁⟩ := exists_finite_nhds (hZ₀.union hY₂).isClosed_compl
    (fun L => f ⁻¹' 𝒱.V₁ L) U₁ (fun L => (𝒱.isOpen₁ L).preimage f.continuous)
    (fun L => ((𝒱.isOpen₁ L).preimage f.continuous).inter
      (isClosed_biUnion_finset fun c _ => isClosed_closure).isOpen_compl)
    (fun x hx => by
      rw [mem_compl_iff, mem_union, not_or] at hx
      by_contra hno
      exact hx.2 (hc₂ fun h => h.elim hx.1 hno))
    (fun L x hx => ⟨hx.2, fun h => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 h
      rw [Finset.mem_filter] at hc
      refine hc.2 (𝒱.mem₁₂ L c (f x) hx.2 ((hO₂ c hc.1).2 hxc) fun g hg => hx.1 (Or.inl ?_))
      exact mem_iUnion.2 ⟨g, hg⟩⟩)
    fun L L' x hx hL hL' => by
      by_contra hne
      obtain ⟨g, hg⟩ := 𝒱.meet₁ L L' _ hL hL' hne
      exact hx (Or.inl (mem_iUnion.2 ⟨g, hg⟩))
  let Y₁ : Set K := ⋃ L ∈ t₁, O₁ L
  have hY₁ : IsOpen Y₁ := isOpen_biUnion fun L hL => (hO₁ L hL).1
  obtain ⟨t₀, O₀, hO₀, -, hc₀⟩ := exists_finite_nhds (hY₁.union hY₂).isClosed_compl
    (fun g => f ⁻¹' 𝒱.V₀ g) (fun g => f ⁻¹' 𝒱.V₀ g)
    (fun g => (𝒱.isOpen₀ g).preimage f.continuous) (fun g => (𝒱.isOpen₀ g).preimage f.continuous)
    (fun x hx => by
      rw [mem_compl_iff, mem_union, not_or] at hx
      by_contra hno
      exact hx.1 (hc₁ fun h => h.elim hno hx.2))
    (fun g => inter_subset_right) fun g g' x _ hg hg' => 𝒱.disjoint₀ g g' _ hg hg'
  let e₀ := t₀.equivFin.symm
  let e₁ := t₁.equivFin.symm
  let e₂ := t₂.equivFin.symm
  let W : Fin t₀.card ⊕ Fin t₁.card ⊕ Fin t₂.card → Set K :=
    Sum.elim (fun i => O₀ (e₀ i)) (Sum.elim (fun i => O₁ (e₁ i)) fun i => O₂ (e₂ i))
  have hWo : ∀ i, IsOpen (W i) := by
    rintro (i | i | i)
    exacts [(hO₀ _ (e₀ i).2).1, (hO₁ _ (e₁ i).2).1, (hO₂ _ (e₂ i).2).1]
  have hWc : (univ : Set K) ⊆ ⋃ i, W i := fun x _ => by
    by_cases h2 : x ∈ Y₂
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h2
      exact mem_iUnion.2 ⟨.inr (.inr (e₂.symm ⟨c, hc⟩)), by simpa [W] using hx⟩
    by_cases h1 : x ∈ Y₁
    · obtain ⟨L, hL, hx⟩ := mem_iUnion₂.1 h1
      exact mem_iUnion.2 ⟨.inr (.inl (e₁.symm ⟨L, hL⟩)), by simpa [W] using hx⟩
    obtain ⟨g, hg, hx⟩ := mem_iUnion₂.1 (hc₀ (show x ∈ (Y₁ ∪ Y₂)ᶜ from
      fun h => h.elim h1 h2))
    exact mem_iUnion.2 ⟨.inl (e₀.symm ⟨g, hg⟩), by simpa [W] using hx⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWo hWc
  have hmem : ∀ i x, φ i x ≠ 0 → x ∈ W i := fun i x hx => hφ i (subset_tsupport _ hx)

  refine ⟨{
    n₀ := t₀.card, n₁ := t₁.card, n₂ := t₂.card
    idx₀ := fun i => e₀ i, idx₁ := fun i => e₁ i, idx₂ := fun i => e₂ i
    w₀ := fun i => φ (.inl i), w₁ := fun i => φ (.inr (.inl i)), w₂ := fun i => φ (.inr (.inr i))
    injective₀ := Subtype.val_injective.comp e₀.injective
    injective₁ := Subtype.val_injective.comp e₁.injective
    injective₂ := Subtype.val_injective.comp e₂.injective
    nonneg₀ := fun i k => φ.nonneg _ k
    nonneg₁ := fun i k => φ.nonneg _ k
    nonneg₂ := fun i k => φ.nonneg _ k
    sum_eq_one := fun k => by
      have := φ.sum_eq_one (mem_univ k)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      rw [← this, add_assoc]
    mem₀ := fun i k h => (hO₀ _ (e₀ i).2).2 (subset_closure (hmem _ k h))
    mem₁ := fun i k h => ((hO₁ _ (e₁ i).2).2 (subset_closure (hmem _ k h))).1
    mem₂ := fun i k h => (hO₂ _ (e₂ i).2).2 (subset_closure (hmem _ k h))
    unique₀ := fun i j k hi hj => ?_
    unique₁ := fun i j k hi hj => ?_
    unique₂ := fun i j k hi hj => ?_
    flag := fun i j k hi hj => ?_ }⟩
  · exact (Subtype.val_injective.comp e₀.injective) (𝒱.disjoint₀ _ _ _
      ((hO₀ _ (e₀ i).2).2 (subset_closure (hmem _ k hi)))
      ((hO₀ _ (e₀ j).2).2 (subset_closure (hmem _ k hj))))
  · by_contra hne
    exact Set.disjoint_left.1 (hd₁ _ (e₁ i).2 _ (e₁ j).2
      fun h => hne (e₁.injective (Subtype.ext h)))
      (subset_closure (hmem _ k hi)) (subset_closure (hmem _ k hj))
  · by_contra hne
    exact Set.disjoint_left.1 (hd₂ _ (e₂ i).2 _ (e₂ j).2
      fun h => hne (e₂.injective (Subtype.ext h)))
      (subset_closure (hmem _ k hi)) (subset_closure (hmem _ k hj))
  · by_contra hr
    exact ((hO₁ _ (e₁ i).2).2 (subset_closure (hmem _ k hi))).2
      (mem_biUnion (Finset.mem_filter.2 ⟨(e₂ j).2, hr⟩) (subset_closure (hmem _ k hj)))

end StrataCover
