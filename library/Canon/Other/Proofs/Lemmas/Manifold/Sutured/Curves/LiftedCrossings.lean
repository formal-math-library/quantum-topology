import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.SideIndex

/-!
# Crossings of a lifted curve with the zeros of a function

A curve in a simply connected space crosses the zeros of a function. If no two consecutive
crossings lie in one component of the zeros, no two crossings at all do, so each component met is
crossed once and separates the ends. Compared with a second curve that is moved by the same
homeomorphism after one period, the first has the fewest crossings in a period.

## Main results

* `Canon.notMem_component_of_lt`
* `Canon.ncard_crossings_le_of_periodic`
-/

noncomputable section

open Set Filter Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] {q : X → ℝ}

/-- A component of the zeros is closed, and so is what is left of them, when they are locally
connected. -/
theorem isClosed_component_and_diff (hq : Continuous q) [LocallyConnectedSpace (q ⁻¹' {0})]
    (x : X) : IsClosed (connectedComponentIn (q ⁻¹' {0}) x) ∧
      IsClosed (q ⁻¹' {0} \ connectedComponentIn (q ⁻¹' {0}) x) := by
  have hZ : IsClosed (q ⁻¹' {0}) := isClosed_singleton.preimage hq
  by_cases hx : x ∈ q ⁻¹' {0}
  · rw [connectedComponentIn_eq_image hx]
    refine ⟨hZ.isClosedMap_subtype_val _ isClosed_connectedComponent, ?_⟩
    rw [show q ⁻¹' {0} \ Subtype.val '' connectedComponent (⟨x, hx⟩ : q ⁻¹' {0}) =
        Subtype.val '' (connectedComponent (⟨x, hx⟩ : q ⁻¹' {0}))ᶜ by
      ext y
      simp]
    exact hZ.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl
  · rw [connectedComponentIn_eq_empty hx, sdiff_empty]
    exact ⟨isClosed_empty, hZ⟩

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [NormalSpace X]
  [LocallyConnectedSpace (q ⁻¹' {0})]

/-- If no two consecutive crossings of a curve lie in one component of the zeros, no two crossings
do. -/
theorem notMem_component_of_lt (hq : Continuous q) {σ : ℝ → X} (hσ : Continuous σ)
    (hfin : ∀ a b, {t ∈ Ioo a b | q (σ t) = 0}.Finite)
    (hsign : ∀ τ, q (σ τ) = 0 → (∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ t < τ)) ∨
      ∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ τ < t))
    (hcons : ∀ a b, a < b → q (σ a) = 0 → q (σ b) = 0 → (∀ t ∈ Ioo a b, q (σ t) ≠ 0) →
      σ b ∉ connectedComponentIn (q ⁻¹' {0}) (σ a))
    {a b : ℝ} (hab : a < b) (ha : q (σ a) = 0) :
    σ b ∉ connectedComponentIn (q ⁻¹' {0}) (σ a) := by
  induction hk : {t ∈ Ioo a b | q (σ t) = 0}.ncard using Nat.strong_induction_on
    generalizing a b with
  | _ k ih =>
    intro hmem
    have hb : q (σ b) = 0 := connectedComponentIn_subset (q ⁻¹' {0}) (σ a) hmem
    rcases {t ∈ Ioo a b | q (σ t) = 0}.eq_empty_or_nonempty with he | ⟨c, hc, hc0⟩
    · exact hcons a b hab ha hb (fun t ht h => eq_empty_iff_forall_notMem.1 he t ⟨ht, h⟩) hmem
    set C := connectedComponentIn (q ⁻¹' {0}) (σ c)
    have hcC : σ c ∈ C := mem_connectedComponentIn hc0
    have hshort : ∀ {u v : ℝ}, u < v → q (σ u) = 0 → a ≤ u → v ≤ b → (u = c ∨ v = c) →
        σ v ∉ connectedComponentIn (q ⁻¹' {0}) (σ u) := fun {u v} huv hu hau hvb hor => by
      refine ih _ (hk ▸ ncard_lt_ncard ⟨fun t ht => ⟨⟨hau.trans_lt ht.1.1,
        ht.1.2.trans_le hvb⟩, ht.2⟩, fun h => ?_⟩ (hfin a b)) huv hu rfl
      have := (h ⟨hc, hc0⟩).1
      rcases hor with rfl | rfl
      exacts [lt_irrefl _ this.1, lt_irrefl _ this.2]
    have haC : σ a ∉ C := fun h =>
      hshort hc.1 ha le_rfl hc.2.le (Or.inr rfl) (connectedComponentIn_eq h ▸ hcC)
    have hdis : Disjoint (connectedComponentIn (q ⁻¹' {0}) (σ a)) C :=
      disjoint_left.2 fun y hy hyC => haC (by
        rw [show C = _ from connectedComponentIn_eq hyC, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn ha)
    obtain ⟨hCc, hCc'⟩ := isClosed_component_and_diff hq (σ c)
    obtain ⟨n, hn⟩ := exists_isSideIndex hq (connectedComponentIn_subset _ _) hCc hCc'
    have honly : ∀ t ∈ Icc a b, t ≠ c → σ t ∉ C := fun t ht htc hmemC => by
      rcases eq_or_ne t a with rfl | hta
      · exact haC hmemC
      rcases eq_or_ne t b with rfl | htb
      · exact disjoint_left.1 hdis hmem hmemC
      have hq0 : q (σ t) = 0 := connectedComponentIn_subset (q ⁻¹' {0}) (σ c) hmemC
      have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
      have htb' : t < b := lt_of_le_of_ne ht.2 htb
      rcases lt_or_gt_of_ne htc with h | h
      · exact hshort h hq0 ht.1 hc.2.le (Or.inr rfl) (connectedComponentIn_eq hmemC ▸ hcC)
      · exact hshort h hc0 hc.1.le ht.2 (Or.inl rfl) hmemC
    have hone := hn.abs_sub_eq_one hσ hc.1 hc.2 hcC honly (hsign c hc0)
    rw [hn.eq_of_isPreconnected isPreconnected_connectedComponentIn hdis hmem
      (mem_connectedComponentIn ha)] at hone
    simp at hone

/-- A curve moved by `g` after each period, no two consecutive crossings of which lie in one
component of the zeros, has in a period no more crossings with a union `B` of components than any
other curve moved by `g`. -/
theorem ncard_crossings_le_of_periodic (hq : Continuous q) (g : X ≃ₜ X)
    (hg : ∀ x, q (g x) = q x) {B : Set X} (hB : B ⊆ q ⁻¹' {0})
    (hBC : ∀ x ∈ B, connectedComponentIn (q ⁻¹' {0}) x ⊆ B) (hBg : ∀ x, g x ∈ B ↔ x ∈ B)
    {σ σ' : ℝ → X} (hσ : Continuous σ) (hσ' : Continuous σ')
    (hper : ∀ t, σ (t + 1) = g (σ t)) (hper' : ∀ t, σ' (t + 1) = g (σ' t))
    (hfin : ∀ a b, {t ∈ Ioo a b | q (σ t) = 0}.Finite)
    (hsign : ∀ τ, q (σ τ) = 0 → (∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ t < τ)) ∨
      ∀ᶠ t in 𝓝[≠] τ, (q (σ t) < 0 ↔ τ < t))
    (hcons : ∀ a b, a < b → q (σ a) = 0 → q (σ b) = 0 → (∀ t ∈ Ioo a b, q (σ t) ≠ 0) →
      σ b ∉ connectedComponentIn (q ⁻¹' {0}) (σ a))
    {t₀ : ℝ} (h₀ : σ t₀ ∉ B) (h₀' : σ' t₀ ∉ B)
    (hfin' : {t ∈ Ioc t₀ (t₀ + 1) | σ' t ∈ B}.Finite) :
    {t ∈ Ioc t₀ (t₀ + 1) | σ t ∈ B}.ncard ≤ {t ∈ Ioc t₀ (t₀ + 1) | σ' t ∈ B}.ncard := by
  classical
  set Z := q ⁻¹' {0}
  set m := {t ∈ Ioc t₀ (t₀ + 1) | σ' t ∈ B}.ncard
  set n := {t ∈ Ioc t₀ (t₀ + 1) | σ t ∈ B}.ncard
  -- the powers of `g`
  have hpow : ∀ k : ℕ, ∃ G : X ≃ₜ X, (∀ x, q (G x) = q x) ∧ (∀ x, G x ∈ B ↔ x ∈ B) ∧
      (∀ t, σ (t + k) = G (σ t)) ∧ ∀ t, σ' (t + k) = G (σ' t) := fun k => by
    induction k with
    | zero => exact ⟨Homeomorph.refl X, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨G, hG, hGB, hGσ, hGσ'⟩ := ih
      refine ⟨G.trans g, fun x => by simp [hg, hG], fun x => by simp [hBg, hGB], fun t => ?_,
        fun t => ?_⟩
      · rw [Nat.cast_succ, ← add_assoc, hper, hGσ]; rfl
      · rw [Nat.cast_succ, ← add_assoc, hper', hGσ']; rfl
  -- the number of times in several periods
  have hcount : ∀ τ : ℝ → X, (∀ k : ℕ, ∀ t, (τ (t + k) ∈ B ↔ τ t ∈ B)) →
      {t ∈ Ioc t₀ (t₀ + 1) | τ t ∈ B}.Finite → ∀ k : ℕ,
      {t ∈ Ioc t₀ (t₀ + k) | τ t ∈ B}.Finite ∧
        {t ∈ Ioc t₀ (t₀ + k) | τ t ∈ B}.ncard = k * {t ∈ Ioc t₀ (t₀ + 1) | τ t ∈ B}.ncard := by
    intro τ hτ hτf k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : {t ∈ Ioc t₀ (t₀ + (k + 1 : ℕ)) | τ t ∈ B} =
          {t ∈ Ioc t₀ (t₀ + k) | τ t ∈ B} ∪
            (fun t => t + (k : ℝ)) '' {t ∈ Ioc t₀ (t₀ + 1) | τ t ∈ B} := by
        ext t
        simp only [mem_ofPred_eq, mem_union, mem_image, mem_Ioc, Nat.cast_succ]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases le_or_gt t (t₀ + k) with h | h
          · exact .inl ⟨⟨h1, h⟩, h3⟩
          · exact .inr ⟨t - k, ⟨⟨by linarith, by linarith⟩,
              (hτ k (t - k)).1 (by rwa [sub_add_cancel])⟩, sub_add_cancel _ _⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨s, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
          · exact ⟨⟨h1, by linarith⟩, h3⟩
          · exact ⟨⟨by linarith [k.cast_nonneg (α := ℝ)], by linarith⟩, (hτ k s).2 h3⟩
      have hd : Disjoint {t ∈ Ioc t₀ (t₀ + k) | τ t ∈ B}
          ((fun t => t + (k : ℝ)) '' {t ∈ Ioc t₀ (t₀ + 1) | τ t ∈ B}) :=
        disjoint_left.2 fun t ht ⟨s, hs, e⟩ => by linarith [ht.1.2, hs.1.1]
      refine hsplit ▸ ⟨ih.1.union (hτf.image _), ?_⟩
      rw [ncard_union_eq hd ih.1 (hτf.image _), ih.2,
        ncard_image_of_injective _ (add_left_injective _)]
      ring
  -- side indices of all components
  have hidx : ∀ x, ∃ i, IsSideIndex q (connectedComponentIn Z x) i := fun x =>
    exists_isSideIndex hq (connectedComponentIn_subset _ _) (isClosed_component_and_diff hq x).1
      (isClosed_component_and_diff hq x).2
  set comps : Set (Set X) := connectedComponentIn Z '' B
  have hidx' : ∀ C : Set X, ∃ i : X → ℤ, C ∈ comps → IsSideIndex q C i := fun C => by
    by_cases hC : C ∈ comps
    · obtain ⟨x, -, rfl⟩ := id hC
      exact (hidx x).imp fun i hi _ => hi
    · exact ⟨fun _ => 0, fun h => absurd h hC⟩
  choose idx hidx using hidx'
  have hCB : ∀ C ∈ comps, C ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hBC x hx
  have hCeq : ∀ C ∈ comps, ∀ y ∈ C, connectedComponentIn Z y = C := by
    rintro _ ⟨x, -, rfl⟩ y hy
    exact (connectedComponentIn_eq hy).symm
  set D : Set X → X → X → ℤ := fun C x y => |idx C x - idx C y|
  -- the components between the two starting points
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℤ, ∀ Λ : Finset (Set X), (↑Λ ⊆ comps) →
      ∑ C ∈ Λ, D C (σ t₀) (σ' t₀) ≤ C₀ := by
    set γ := PathConnectedSpace.somePath (σ t₀) (σ' t₀)
    have hcpt : IsCompact (Subtype.val ⁻¹' range γ : Set Z) :=
      (IsClosedEmbedding.subtypeVal (isClosed_singleton.preimage hq)).isCompact_preimage
        (isCompact_range γ.continuous)
    obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover connectedComponent
      (fun _ => isOpen_connectedComponent) fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponent⟩
    set L : Finset (Set X) := Finset.image (fun z : Z => connectedComponentIn Z (z : X)) s
    refine ⟨∑ C ∈ L, D C (σ t₀) (σ' t₀), fun Λ hΛ => ?_⟩
    have hzero : ∀ C ∈ Λ, C ∉ L → D C (σ t₀) (σ' t₀) = 0 := fun C hC hCL => by
      have hd : Disjoint (range γ) C := disjoint_left.2 fun y hy hyC => hCL (by
        have hyZ : y ∈ Z := hB (hCB C (hΛ hC) hyC)
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hs (show (⟨y, hyZ⟩ : Z) ∈ _ from hy))
        refine Finset.mem_image.2 ⟨z, hz, ?_⟩
        rw [← hCeq C (hΛ hC) y hyC]
        exact connectedComponentIn_eq (by
          rw [connectedComponentIn_eq_image z.2]
          exact ⟨_, hyz, rfl⟩))
      simp [D, (hidx C (hΛ hC)).eq_of_isPreconnected (isPreconnected_range γ.continuous) hd
        ⟨0, γ.source⟩ ⟨1, γ.target⟩]
    calc ∑ C ∈ Λ, D C (σ t₀) (σ' t₀)
        = ∑ C ∈ Λ ∩ L, D C (σ t₀) (σ' t₀) := (Finset.sum_subset Finset.inter_subset_left
          fun C hC hCn => hzero C hC fun h => hCn (Finset.mem_inter.2 ⟨hC, h⟩)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun C _ _ => abs_nonneg _
  -- one comparison for several periods
  have hmain : ∀ k : ℕ, ((k * n : ℕ) : ℤ) ≤ 2 * C₀ + (k * m : ℕ) := by
    intro k
    obtain ⟨G, hG, hGB, hGσ, hGσ'⟩ := hpow k
    have hper₁ : ∀ τ : ℝ → X, (∀ t, τ (t + 1) = g (τ t)) → ∀ k : ℕ, ∀ t,
        (τ (t + k) ∈ B ↔ τ t ∈ B) := fun τ hτ k t => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← add_assoc, hτ, hBg, ih]
    have hTf : {t ∈ Ioc t₀ (t₀ + 1) | σ t ∈ B}.Finite :=
      (hfin t₀ (t₀ + 2)).subset fun t ht => ⟨⟨ht.1.1, by linarith [ht.1.2]⟩, hB ht.2⟩
    obtain ⟨hTk, hTn⟩ := hcount σ (hper₁ σ hper) hTf k
    obtain ⟨hTk', hTm⟩ := hcount σ' (hper₁ σ' hper') hfin' k
    set T := hTk.toFinset
    set T' := hTk'.toFinset
    have hend : ∀ τ : ℝ → X, (∀ t, τ (t + 1) = g (τ t)) → τ t₀ ∉ B → τ (t₀ + k) ∉ B :=
      fun τ hτ h h' => h ((hper₁ τ hτ k t₀).1 h')
    -- the components of the first curve
    set f : ℝ → Set X := fun t => connectedComponentIn Z (σ t)
    have hTB : ∀ t ∈ T, σ t ∈ B := fun t ht => (hTk.mem_toFinset.1 ht).2
    have hinj : InjOn f T := fun u hu v hv e => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact notMem_component_of_lt hq hσ hfin hsign hcons h (hB (hTB u hu))
          (show σ v ∈ f u from e ▸ mem_connectedComponentIn (hB (hTB v hv)))
      · exact notMem_component_of_lt hq hσ hfin hsign hcons h (hB (hTB v hv))
          (show σ u ∈ f v from e.symm ▸ mem_connectedComponentIn (hB (hTB u hu)))
    set Λ := T.image f
    have hΛ : (↑Λ : Set (Set X)) ⊆ comps := fun C hC => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hC
      exact mem_image_of_mem _ (hTB t ht)
    have hcard : (Λ.card : ℤ) = (k * n : ℕ) := by
      rw [Finset.card_image_of_injOn hinj, ← ncard_eq_toFinset_card _ hTk, hTn]
    have hone : ∀ C ∈ Λ, D C (σ t₀) (σ (t₀ + k)) = 1 := fun C hC => by
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨⟨hτ1, hτ2⟩, hτB⟩ := hTk.mem_toFinset.1 hτ
      have hτk : τ < t₀ + k :=
        lt_of_le_of_ne hτ2 fun e => hend σ hper h₀ (e ▸ hτB)
      have honly : ∀ t ∈ Icc t₀ (t₀ + (k : ℝ)), t ≠ τ → σ t ∉ f τ := fun t ht hne hmem => by
        have htB : σ t ∈ B := hBC _ hτB hmem
        have htT : t ∈ T := hTk.mem_toFinset.2
          ⟨⟨lt_of_le_of_ne ht.1 fun e => h₀ (e ▸ htB), ht.2⟩, htB⟩
        exact hne (hinj htT hτ (connectedComponentIn_eq hmem).symm)
      exact (abs_sub_comm _ _).trans ((hidx _ (hΛ hC)).abs_sub_eq_one hσ hτ1 hτk
        (mem_connectedComponentIn (hB hτB)) honly (hsign τ (hB hτB)))
    -- the second curve
    have hsecond : ∑ C ∈ Λ, D C (σ' t₀) (σ' (t₀ + k)) ≤ (k * m : ℕ) := by
      have hle : ∀ C ∈ Λ, D C (σ' t₀) (σ' (t₀ + k)) ≤ ((T'.filter fun t => σ' t ∈ C).card : ℤ) :=
        fun C hC => by
        have heq : {t ∈ Icc t₀ (t₀ + k) | σ' t ∈ C} = ↑(T'.filter fun t => σ' t ∈ C) := by
          ext t
          simp only [Finset.coe_filter, mem_ofPred_eq, mem_Icc]
          rw [show (t ∈ T') ↔ _ from hTk'.mem_toFinset]
          simp only [mem_ofPred_eq, mem_Ioc]
          exact ⟨fun h => ⟨⟨⟨lt_of_le_of_ne h.1.1 fun e => h₀' (e ▸ hCB C (hΛ hC) h.2), h.1.2⟩,
            hCB C (hΛ hC) h.2⟩, h.2⟩, fun h => ⟨⟨h.1.1.1.le, h.1.1.2⟩, h.2⟩⟩
        have h := (hidx C (hΛ hC)).abs_sub_le_ncard hσ'
          (le_add_of_nonneg_right (k.cast_nonneg (α := ℝ))) (fun h => h₀' (hCB C (hΛ hC) h))
          (fun h => hend σ' hper' h₀' (hCB C (hΛ hC) h)) (heq ▸ Finset.finite_toSet _)
        rwa [heq, ncard_coe_finset, abs_sub_comm] at h
      have hdisj : (↑Λ : Set (Set X)).PairwiseDisjoint fun C => T'.filter fun t => σ' t ∈ C :=
        fun C hC C' hC' hne => Finset.disjoint_left.2 fun t ht ht' => hne (by
          rw [← hCeq C (hΛ hC) _ (Finset.mem_filter.1 ht).2,
            hCeq C' (hΛ hC') _ (Finset.mem_filter.1 ht').2])
      calc ∑ C ∈ Λ, D C (σ' t₀) (σ' (t₀ + k))
          ≤ ∑ C ∈ Λ, ((T'.filter fun t => σ' t ∈ C).card : ℤ) := Finset.sum_le_sum hle
        _ = ((Λ.biUnion fun C => T'.filter fun t => σ' t ∈ C).card : ℤ) := by
          rw [Finset.card_biUnion hdisj, Nat.cast_sum]
        _ ≤ (T'.card : ℤ) := by
          exact_mod_cast Finset.card_le_card
            (Finset.biUnion_subset.2 fun C _ => Finset.filter_subset _ _)
        _ = (k * m : ℕ) := by rw [← ncard_eq_toFinset_card _ hTk', hTm]
    -- the ends moved by the power
    have hGC : ∀ C ∈ comps, G ⁻¹' C ∈ comps ∧
        D C (G (σ t₀)) (G (σ' t₀)) = D (G ⁻¹' C) (σ t₀) (σ' t₀) := fun C hC => by
      obtain ⟨x, hx, hxC⟩ := id hC
      have hZG : G ⁻¹' Z = Z := Set.ext fun y => by simp [Z, hG]
      have hpre : G ⁻¹' C = connectedComponentIn Z (G.symm x) := by
        rw [← hxC, ← G.image_symm, G.symm.image_connectedComponentIn (hB hx), G.image_symm,
          hZG]
      have hmem : G ⁻¹' C ∈ comps := hpre ▸ mem_image_of_mem _
        ((hGB _).1 (by rwa [G.apply_symm_apply]))
      exact ⟨hmem, congrArg abs (((hidx C hC).comp_homeomorph G hG).sub_eq_sub (hidx _ hmem)
        (σ t₀) (σ' t₀))⟩
    have hthird : ∑ C ∈ Λ, D C (σ (t₀ + k)) (σ' (t₀ + k)) ≤ C₀ := by
      rw [hGσ, hGσ', Finset.sum_congr rfl fun C hC => (hGC C (hΛ hC)).2,
        ← Finset.sum_image (g := fun C => G ⁻¹' C) (f := fun C => D C (σ t₀) (σ' t₀))
          fun C _ C' _ e => G.surjective.preimage_injective e]
      refine hC₀ _ fun C hC => ?_
      obtain ⟨C', hC', rfl⟩ := Finset.mem_image.1 hC
      exact (hGC C' (hΛ hC')).1
    calc ((k * n : ℕ) : ℤ) = ∑ C ∈ Λ, D C (σ t₀) (σ (t₀ + k)) := by
          rw [← hcard, Finset.card_eq_sum_ones, Finset.sum_congr rfl hone]
          simp
      _ ≤ ∑ C ∈ Λ, (D C (σ t₀) (σ' t₀) + D C (σ' t₀) (σ' (t₀ + k)) +
            D C (σ (t₀ + k)) (σ' (t₀ + k))) := Finset.sum_le_sum fun C _ => by
          have h1 := abs_sub_le (idx C (σ t₀)) (idx C (σ' (t₀ + k))) (idx C (σ (t₀ + k)))
          have h2 := abs_sub_le (idx C (σ t₀)) (idx C (σ' t₀)) (idx C (σ' (t₀ + k)))
          have h3 := abs_sub_comm (idx C (σ' (t₀ + k))) (idx C (σ (t₀ + k)))
          simp only [D]
          linarith
      _ ≤ C₀ + (k * m : ℕ) + C₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          exact add_le_add (add_le_add (hC₀ Λ hΛ) hsecond) hthird
      _ = 2 * C₀ + (k * m : ℕ) := by ring
  by_contra hlt
  have hC : 0 ≤ C₀ := by simpa using hC₀ ∅ (by simp)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * C₀ + 1 :=
    ⟨(2 * C₀ + 1).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have := hmain k
  push_cast at this
  nlinarith [show (m : ℤ) + 1 ≤ n by exact_mod_cast (not_le.1 hlt)]

end Canon
