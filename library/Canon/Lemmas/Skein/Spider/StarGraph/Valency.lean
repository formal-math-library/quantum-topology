/-
The number of arcs that begin at a point of a plane graph.
-/
import Canon.Lemmas.Skein.Spider.StarGraph.Trimmed

/-!
# The number of arcs of a star

When finitely many arcs in a plane set begin at a point and form a neighbourhood of it, their number
depends on the set and the point alone. In a compact set that has such arcs at each of its points
the number is two at all but finitely many points.

## Main results

* `Skein.IsStar.card_eq`: the number of arcs.
* `Skein.finite_setOf_isStar`: the points with a given number of arcs, other than two.
-/

open Set Topology Filter

namespace Skein

variable {G : Set ℂ} {z : ℂ} {m n : ℕ} {γ : Fin m → ℝ → ℂ} {δ : Fin n → ℝ → ℂ}

namespace IsStar

/-- The centre of a star belongs to the set. -/
theorem mem (h : IsStar G z γ) : z ∈ G := by
  obtain ⟨U, -, hU⟩ := h.isOpen 1 (by norm_num)
  exact (hU.ge (.inl rfl)).1

/-- Two arcs of a star meet only in the centre. -/
theorem inter_subset (h : IsStar G z γ) {i j : Fin m} (hij : i ≠ j) :
    γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 ⊆ {z} := by
  rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
  obtain rfl := (h.eq_of_eq i j s hs t ht e.symm).resolve_left hij
  exact e.symm.trans (h.zero j)

/-- The arcs of a star form a neighbourhood of the centre. -/
theorem mem_nhdsWithin (h : IsStar G z γ) : {z} ∪ ⋃ i, γ i '' Ico 0 1 ∈ 𝓝[G] z := by
  obtain ⟨U, hU, e⟩ := h.isOpen 1 (by norm_num)
  exact e ▸ inter_mem_nhdsWithin G (hU.mem_nhds (e.ge (.inl rfl)).2)

/-- The first points of an arc of a star lie on one arc of another star with the same centre. -/
theorem exists_eventually_mem (h : IsStar G z γ) (h' : IsStar G z δ) (i : Fin m) :
    ∃ j, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᶠ t in 𝓝[>] (0 : ℝ), γ i t ∈ δ j '' Ioo 0 ε := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ht : Tendsto (γ i) (𝓝[>] 0) (𝓝 z) := by
    have := h.continuousOn i 0 h0
    rw [ContinuousWithinAt, h.zero, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at this
    exact this.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have key : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t ∈ Ioc 0 1 ∧ ∃ j, γ i t ∈ δ j '' Ioo 0 ε := fun ε hε => by
    obtain ⟨U, hU, hUG⟩ := h'.isOpen ε hε
    filter_upwards [ht.eventually (hU.mem_nhds (hUG.ge (.inl rfl)).2), Ioc_mem_nhdsGT zero_lt_one]
      with t ht ht1
    have ht1' := Ioc_subset_Icc_self ht1
    have hne : γ i t ≠ z := fun e => ht1.1.ne' (h.injOn i ht1' h0 (e.trans (h.zero i).symm))
    obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 ((hUG.le ⟨h.mapsTo i ht1', ht⟩).resolve_left hne)
    exact ⟨ht1, j, s, ⟨hs.1.lt_of_ne fun e' => hne (by rw [← e, ← e', h'.zero]), hs.2⟩, e⟩
  have hz {k} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : δ k s ≠ z := fun e =>
    hs.1.ne' (h'.injOn k (Ioo_subset_Icc_self hs) h0 (e.trans (h'.zero k).symm))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (key 1 (by norm_num))
  obtain ⟨-, j, s, hs, hj⟩ := hsub (right_mem_Ioc.2 hu)
  have hc (k) : IsClosed (δ k '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (h'.continuousOn k)).isClosed
  have hK : γ i '' Ioc 0 u ⊆ δ j '' Icc 0 1 := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Ioc.image _
      ((h.continuousOn i).mono fun t ht => Ioc_subset_Icc_self (hsub ht).1)) _
      (⋃ k : {k // k ≠ j}, δ k '' Icc 0 1) (hc j) (isClosed_iUnion_of_finite fun k => hc k) ?_
      ?_).resolve_right fun hK => ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨-, k, hk⟩ := hsub ht
      have hk := image_mono Ioo_subset_Icc_self hk
      by_cases hkj : k = j
      exacts [.inl (hkj ▸ hk), .inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩)]
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, ht, rfl⟩, ⟨s₁, hs₁, e₁⟩, h₂⟩
      obtain ⟨⟨k, hk⟩, s₂, hs₂, e₂⟩ := mem_iUnion.1 h₂
      obtain rfl := (h'.eq_of_eq k j s₂ hs₂ s₁ hs₁ (e₂.trans e₁.symm)).resolve_left hk
      obtain ⟨-, l, s₃, hs₃, e₃⟩ := hsub ht
      exact hz hs₃ (e₃.trans (e₁.symm.trans (h'.zero j)))
    · obtain ⟨⟨k, hk⟩, s', hs', e⟩ := mem_iUnion.1 (hK (mem_image_of_mem _ (right_mem_Ioc.2 hu)))
      have := (h'.eq_of_eq k j s' hs' s (Ioo_subset_Icc_self hs) (e.trans hj.symm)).resolve_left hk
      exact hs.1.ne' this
  refine ⟨j, fun ε hε => ?_⟩
  filter_upwards [key ε hε, Ioc_mem_nhdsGT hu] with t ⟨ht1, k, s, hs, e⟩ htu
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le hε.2⟩
  obtain ⟨s', hs', e'⟩ := hK (mem_image_of_mem _ htu)
  rcases h'.eq_of_eq k j s (Ioo_subset_Icc_self hs1) s' hs' (e.trans e'.symm) with rfl | rfl
  · exact ⟨s, hs, e⟩
  · exact absurd (e.trans (e'.symm.trans (h'.zero j))) (hz hs1)

/-- A star does not have more arcs than another star with the same centre. -/
theorem card_le (h : IsStar G z γ) (h' : IsStar G z δ) : m ≤ n := by
  choose f hf using h.exists_eventually_mem h'
  choose g hg using h'.exists_eventually_mem h
  have hgf : Function.LeftInverse g f := fun i => by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (Filter.inter_mem
      (hg (f i) 1 (by norm_num)) (Ioc_mem_nhdsGT zero_lt_one))
    obtain ⟨t, ⟨s, hs, e⟩, ht⟩ := ((hf i u ⟨hu, (hsub (right_mem_Ioc.2 hu)).2.2⟩).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨t', ht', e'⟩ := (hsub (Ioo_subset_Ioc_self hs)).1
    exact (h.eq_of_eq _ i t' (Ioo_subset_Icc_self ht') t (Ioc_subset_Icc_self ht)
      (e'.trans e)).resolve_right ht.1.ne'
  simpa using Fintype.card_le_of_injective f hgf.injective

/-- **The number of arcs** that begin at a point. -/
theorem card_eq (h : IsStar G z γ) (h' : IsStar G z δ) : m = n :=
  (h.card_le h').antisymm (h'.card_le h)

/-- At an inner point of an arc of a star two arcs begin. -/
theorem exists_isStar_two (h : IsStar G z γ) (i : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ δ : Fin 2 → ℝ → ℂ, IsStar G (γ i t) δ := by
  obtain ⟨u, hu, hut, hut'⟩ : ∃ u > 0, u < t ∧ t + u < 1 := by
    obtain ⟨u, hu, hu'⟩ := exists_between (lt_min ht.1 (sub_pos.2 ht.2))
    exact ⟨u, hu, hu'.trans_le (min_le_left _ _), by linarith [min_le_right t (1 - t)]⟩
  let ε (k : Fin 2) : ℝ := if k = 0 then u else -u
  have hε (k) : ε k ≠ 0 := by
    dsimp only [ε]
    split_ifs <;> simp [hu.ne']
  have hm (k) : MapsTo (fun s => t + ε k * s) (Icc (0 : ℝ) 1) (Icc 0 1) := fun s hs => by
    have := mul_le_of_le_one_right hu.le hs.2
    have := mul_nonneg hu.le hs.1
    dsimp only [ε]
    split_ifs <;> constructor <;> linarith
  refine (exists_isStar (G := G) (z := γ i t) (γ := fun k s => γ i (t + ε k * s))
    (h.mapsTo i (Ioo_subset_Icc_self ht)) (fun k => ⟨(h.continuousOn i).comp (by fun_prop) (hm k),
      fun s hs s' hs' e => mul_left_cancel₀ (hε k)
        (add_left_cancel (h.injOn i (hm k hs) (hm k hs') e)), by simp,
      fun s hs => h.mapsTo i (hm k hs)⟩) ?_ ?_ univ_mem).imp fun δ hδ => hδ.1
  · rintro k l hkl _ ⟨⟨s, hs, rfl⟩, s', hs', e⟩
    have e := add_left_cancel (h.injOn i (hm l hs') (hm k hs) e)
    have : s = 0 := by
      have h₁ := hs.1
      have h₂ := hs'.1
      fin_cases k <;> fin_cases l <;> simp [ε] at hkl e <;> nlinarith
    simp [this]
  · obtain ⟨U, hU, hUG⟩ := h.isOpen 1 (by norm_num)
    let C : Set ℂ := (⋃ k : {k // k ≠ i}, γ k '' Icc 0 1) ∪ γ i '' (Icc 0 1 \ Ioo (t - u) (t + u))
    have hC : IsClosed C := (isClosed_iUnion_of_finite fun k : {k // k ≠ i} =>
      (isCompact_Icc.image_of_continuousOn (h.continuousOn k)).isClosed).union
        ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
          ((h.continuousOn i).mono sdiff_subset)).isClosed
    refine _root_.mem_nhdsWithin.2 ⟨U \ C, hU.sdiff hC, ⟨?_, ?_⟩, ?_⟩
    · exact (hUG.ge (.inr (mem_iUnion.2 ⟨i, t, ⟨ht.1.le, ht.2⟩, rfl⟩))).2
    · rintro (hk | ⟨s, hs, e⟩)
      · obtain ⟨⟨k, hk⟩, s, hs, e⟩ := mem_iUnion.1 hk
        exact (h.eq_of_eq k i s hs t (Ioo_subset_Icc_self ht) e).elim hk ht.1.ne'
      · obtain rfl := h.injOn i hs.1 (Ioo_subset_Icc_self ht) e
        exact hs.2 ⟨by linarith, by linarith⟩
    · rintro w ⟨⟨hwU, hwC⟩, hwG⟩
      obtain ⟨s, hs, rfl⟩ : w ∈ γ i '' Ioo (t - u) (t + u) := by
        rcases hUG.le ⟨hwG, hwU⟩ with rfl | hw
        · exact absurd (.inr ⟨0, ⟨by norm_num, fun h => by linarith [h.1]⟩, h.zero i⟩) hwC
        · obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hw
          have hs := Ico_subset_Icc_self hs
          by_cases hk : k = i
          · subst hk
            exact ⟨s, by_contra fun h' => hwC (.inr ⟨s, ⟨hs, h'⟩, rfl⟩), rfl⟩
          · exact absurd (.inl (mem_iUnion.2 ⟨⟨k, hk⟩, s, hs, rfl⟩)) hwC
      refine .inr (mem_iUnion.2 ?_)
      rcases le_total t s with hts | hts
      · refine ⟨0, (s - t) / u, ⟨div_nonneg (sub_nonneg.2 hts) hu.le, ?_⟩, ?_⟩
        · rw [div_lt_one hu]
          linarith [hs.2]
        · simp [ε, mul_div_cancel₀ _ hu.ne']
      · refine ⟨1, (t - s) / u, ⟨div_nonneg (sub_nonneg.2 hts) hu.le, ?_⟩, ?_⟩
        · rw [div_lt_one hu]
          linarith [hs.1]
        · simp [ε, mul_div_cancel₀ _ hu.ne']

/-- The image of a star in a compact set. -/
theorem image (h : IsStar G z γ) (hG : IsCompact G) {θ : ℂ → ℂ} (hc : ContinuousOn θ G)
    (hi : InjOn θ G) : IsStar (θ '' G) (θ z) fun i => θ ∘ γ i where
  continuousOn i := hc.comp (h.continuousOn i) (h.mapsTo i)
  injOn i := hi.comp (h.injOn i) (h.mapsTo i)
  zero i := congrArg θ (h.zero i)
  mapsTo i _ ht := mem_image_of_mem θ (h.mapsTo i ht)
  eq_of_eq i j s hs t ht e := h.eq_of_eq i j s hs t ht (hi (h.mapsTo i hs) (h.mapsTo j ht) e)
  isOpen r hr := by
    obtain ⟨U, hU, hUG⟩ := h.isOpen r hr
    refine ⟨(θ '' (G \ U))ᶜ, ((hG.diff hU).image_of_continuousOn
      (hc.mono sdiff_subset)).isClosed.isOpen_compl, ?_⟩
    have : {θ z} ∪ ⋃ i, θ ∘ γ i '' Ico 0 r = θ '' (G ∩ U) := by
      rw [hUG, image_union, image_singleton, image_iUnion]
      simp only [image_comp]
    rw [this]
    ext w
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      exact ⟨x, ⟨hx, by_contra fun hxU => hw ⟨x, ⟨hx, hxU⟩, rfl⟩⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      exact hy.2 (hi hy.1 hx.1 e ▸ hx.2)

end IsStar

/-- A compact set with a star at each of its points has finitely many points at which a given number
of arcs begin, other than two. -/
theorem finite_setOf_isStar (hG : IsCompact G)
    (h : ∀ z ∈ G, ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), IsStar G z γ) (hn : n ≠ 2) :
    {z | ∃ γ : Fin n → ℝ → ℂ, IsStar G z γ}.Finite := by
  have key : ∀ x ∈ G, ∃ U ∈ 𝓝 x, ∀ z ∈ U, (∃ γ : Fin n → ℝ → ℂ, IsStar G z γ) → z = x := by
    intro x hx
    obtain ⟨m, γ, hγ⟩ := h x hx
    obtain ⟨U, hU, hUG⟩ := hγ.isOpen 1 (by norm_num)
    refine ⟨U, hU.mem_nhds (hUG.ge (.inl rfl)).2, fun z hz ⟨δ, hδ⟩ => ?_⟩
    rcases hUG.le ⟨hδ.mem, hz⟩ with e | hz'
    · exact e
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hz'
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hγ.zero i
    · obtain ⟨γ', hγ'⟩ := hγ.exists_isStar_two i ⟨ht0, ht.2⟩
      exact absurd (hδ.card_eq hγ') hn
  choose! U hU hUV using key
  obtain ⟨t, htG, ht⟩ := hG.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun z hz => ?_
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz.choose_spec.mem)
  exact hUV x (htG x hx) z hzx hz ▸ hx

end Skein
