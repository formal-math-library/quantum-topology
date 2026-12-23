import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CircleDiscs

/-!
# The sides of a region along the bands of a crossing

A region with a part of each of two crossing sets in its frontier is near each point of such a part
on one side of the band. The side is the same along a preconnected part, so when both parts are
connected the bands can be turned so that the region is on their positive sides and is the positive
quadrant in the tube at the common points of the parts.

## Main definitions

* `Canon.Crossing.SeesRegion`

## Main results

* `Canon.exists_uniform_band_sign`, `Canon.exists_band_sign_of_frontier`
* `Canon.Crossing.SeesRegion.exists_pos`
-/

noncomputable section

open Set Filter Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two signs of a band at one point of a part agree. -/
theorem pos_mul_of_band_signs {A : Type*} [TopologicalSpace A] {b : A × Ioo (-1 : ℝ) 1 → X}
    {W : Set X} {A₀ : Set A} {y : A} (hy : y ∈ A₀) {ε ε' : ℝ} (hε : ε ≠ 0) (hε' : ε' ≠ 0)
    (h : ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε * q.2))
    (h' : ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε' * q.2)) :
    0 < ε * ε' := by
  have ht : ∀ᶠ t : Ioo (-1 : ℝ) 1 in 𝓝 ⟨0, by simp⟩, (0 ≤ ε * t ↔ 0 ≤ ε' * t) := by
    filter_upwards [((Continuous.prodMk_right y).tendsto _).eventually (h.and h')] with t ht
    exact (ht.1 hy).symm.trans (ht.2 hy)
  rw [nhds_subtype, eventually_comap] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 ht
  set t : ℝ := min δ 1 / 2
  have ht0 : 0 < t := half_pos (lt_min hδ one_pos)
  have h1 : t < δ := by simp only [t]; linarith [min_le_left δ 1]
  have h2 : t < 1 := by simp only [t]; linarith [min_le_right δ 1]
  have hp := hball (y := t) (by simpa [abs_of_pos ht0] using h1) ⟨t, by linarith, h2⟩ rfl
  simp only [mul_nonneg_iff_of_pos_right ht0] at hp
  rcases lt_or_gt_of_ne hε with h0 | h0 <;> rcases lt_or_gt_of_ne hε' with h0' | h0'
  · exact mul_pos_of_neg_of_neg h0 h0'
  · exact absurd (hp.2 h0'.le) h0.not_ge
  · exact absurd (hp.1 h0.le) h0'.not_ge
  · exact mul_pos h0 h0'

/-- A sign given near each point of a preconnected part of the middle of a band is one sign. -/
theorem exists_uniform_band_sign {A : Type*} [TopologicalSpace A] {b : A × Ioo (-1 : ℝ) 1 → X}
    {W : Set X} {A₀ : Set A} (hA : IsPreconnected A₀)
    (h : ∀ y ∈ A₀, ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
      q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε * q.2)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y ∈ A₀, ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
      q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε * q.2) := by
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  let P : ℝ → A × Ioo (-1 : ℝ) 1 → Prop := fun ε q => q.1 ∈ A₀ → (b q ∈ W ↔ 0 ≤ ε * q.2)
  let V : ℝ → Set A := fun ε => {y | ∀ᶠ q in 𝓝 (y, o), P ε q}
  have hV : ∀ ε, IsOpen (V ε) := fun ε => isOpen_iff_mem_nhds.2 fun y hy => by
    exact ((Continuous.prodMk_left o).tendsto y).eventually (eventually_eventually_nhds.2 hy)
  have hsub : A₀ ⊆ V 1 ∪ V (-1) := fun y hy => by
    obtain ⟨ε, hε, hev⟩ := h y hy
    rcases lt_or_gt_of_ne hε with h0 | h0
    · refine .inr (hev.mono fun q hq hqA => (hq hqA).trans ?_)
      rw [neg_one_mul, neg_nonneg, mul_nonneg_iff_pos_imp_nonneg]
      exact ⟨fun hh => not_lt.1 fun ht => absurd (hh.2 ht) h0.not_ge, fun hh =>
        ⟨fun hp => absurd hp h0.not_gt, fun ht => absurd ht hh.not_gt⟩⟩
    · exact .inl (hev.mono fun q hq hqA => (hq hqA).trans (by
        rw [one_mul, mul_nonneg_iff_of_pos_left h0]))
  have hdis : A₀ ∩ (V 1 ∩ V (-1)) = ∅ := eq_empty_iff_forall_notMem.2 fun y ⟨hy, h1, h2⟩ => by
    have := pos_mul_of_band_signs hy one_ne_zero (neg_ne_zero.2 one_ne_zero) h1 h2
    linarith
  rcases isPreconnected_iff_subset_of_disjoint.1 hA _ _ (hV 1) (hV (-1)) hsub hdis with hs | hs
  · exact ⟨1, .inl rfl, fun y hy => hs hy⟩
  · exact ⟨-1, .inr rfl, fun y hy => hs hy⟩

/-- At a point of the middle of a band in the frontier of a closed set whose points off the middle
are inner ones of it near there, the middle being in the set, the set is one side of the band. -/
theorem exists_band_sign_of_frontier {A : Set X} [LocallyConnectedSpace A]
    {b : A × Ioo (-1 : ℝ) 1 → X} (hb : IsOpenEmbedding b) (hb0 : ∀ x, b (x, ⟨0, by simp⟩) = x)
    (hbA : ∀ q, b q ∈ A → (q.2 : ℝ) = 0) {W U : Set X} (hW : IsClosed W) (hU : IsOpen U)
    (hUW : U ⊆ W) (hUA : Disjoint U A) (y : A)
    (hoff : ∀ᶠ u in 𝓝 (y : X), u ∈ W → u ∉ A → u ∈ U)
    (hmid : ∀ᶠ y' : A in 𝓝 y, (y' : X) ∈ W)
    (hin : (y : X) ∈ closure U) (hout : (y : X) ∈ closure Wᶜ) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), b q ∈ W ↔ 0 ≤ ε * q.2 := by
  let o : Ioo (-1 : ℝ) 1 := ⟨0, by simp⟩
  have hev : ∀ᶠ q in 𝓝 (y, o), (b q ∈ W → b q ∉ A → b q ∈ U) ∧ (q.1 : X) ∈ W := by
    have ht : Tendsto b (𝓝 (y, o)) (𝓝 (y : X)) := hb.continuous.tendsto' _ _ (hb0 y)
    exact (ht.eventually hoff).and ((continuous_fst.tendsto (y, o)).eventually hmid)
  obtain ⟨G₀, hG₀, J, hJ, hGJ⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨G, ⟨hGo, hyG, hGc⟩, hGG⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 hG₀
  rw [nhds_subtype, mem_comap] at hJ
  obtain ⟨J', hJ', hJsub⟩ := hJ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hJ'
  have hbox : ∀ y' ∈ G, ∀ t : Ioo (-1 : ℝ) 1, |(t : ℝ)| < δ →
      (b (y', t) ∈ W → b (y', t) ∉ A → b (y', t) ∈ U) ∧ (y' : X) ∈ W := fun y' hy' t ht =>
    hGJ (mk_mem_prod (hGG hy') (hJsub (hball (by simpa [o, Real.dist_eq] using ht))))
  -- each half of the box is inside or outside
  let H : ℝ → Set (Ioo (-1 : ℝ) 1) := fun s => {t | |(t : ℝ)| < δ ∧ 0 < s * t}
  have hhalf : ∀ s, s = 1 ∨ s = -1 →
      b '' (G ×ˢ H s) ⊆ U ∨ b '' (G ×ˢ H s) ⊆ Wᶜ := fun s hs => by
    have hH : IsPreconnected (H s) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      rcases hs with rfl | rfl
      · convert isPreconnected_Ioo (a := (0 : ℝ)) (b := min δ 1) using 1
        ext t
        simp only [mem_image, mem_ofPred_eq, one_mul, mem_Ioo, lt_min_iff, H]
        exact ⟨fun ⟨u, ⟨hu, hu0⟩, e⟩ => e ▸ ⟨hu0, (le_abs_self _).trans_lt hu, u.2.2⟩,
          fun ⟨h0, hd, h1⟩ => ⟨⟨t, by linarith, h1⟩, ⟨by rwa [abs_of_pos h0], h0⟩, rfl⟩⟩
      · convert isPreconnected_Ioo (a := max (-δ) (-1)) (b := (0 : ℝ)) using 1
        ext t
        simp only [mem_image, mem_ofPred_eq, neg_one_mul, neg_pos, mem_Ioo, max_lt_iff, H]
        exact ⟨fun ⟨u, ⟨hu, hu0⟩, e⟩ => e ▸ ⟨⟨(abs_lt.1 hu).1, u.2.1⟩, hu0⟩,
          fun ⟨⟨hd, h1⟩, h0⟩ => ⟨⟨t, h1, by linarith⟩,
            ⟨by rw [abs_of_neg h0]; linarith, h0⟩, rfl⟩⟩
    refine (hGc.isPreconnected.prod hH |>.image b hb.continuous.continuousOn).subset_or_subset hU
      hW.isOpen_compl (disjoint_compl_right.mono_left hUW) ?_
    rintro _ ⟨⟨y', t⟩, ⟨hy', ht, ht0⟩, rfl⟩
    by_cases hw : b (y', t) ∈ W
    · refine .inl ((hbox y' hy' t ht).1 hw fun hA => ?_)
      rw [hbA _ hA, mul_zero] at ht0
      exact ht0.false
    · exact .inr hw
  have hbox0 : G ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ} ∈ 𝓝 (y, o) :=
    (hGo.prod (isOpen_lt continuous_subtype_val.abs continuous_const)).mem_nhds
      ⟨hyG, by simpa [o] using hδ⟩
  have hnhds : b '' (G ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < δ}) ∈ 𝓝 (y : X) := by
    rw [← hb0 y]
    exact hb.image_mem_nhds.2 hbox0
  obtain ⟨_, ⟨⟨y₁, t₁⟩, ⟨hy₁, ht₁⟩, rfl⟩, hu₁⟩ := mem_closure_iff_nhds.1 hin _ hnhds
  obtain ⟨_, ⟨⟨y₂, t₂⟩, ⟨hy₂, ht₂⟩, rfl⟩, hu₂⟩ := mem_closure_iff_nhds.1 hout _ hnhds
  have hzero : ∀ y' : A, ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) = 0 → b (y', t) = y' := fun y' t ht => by
    rw [show t = o from Subtype.ext ht]
    exact hb0 y'
  have hsign : ∀ t : ℝ, t ≠ 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * t := fun t ht => by
    rcases lt_or_gt_of_ne ht with h0 | h0
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  obtain ⟨s, hs, hs₁⟩ := hsign t₁ fun h0 => hUA.notMem_of_mem_left hu₁ (hzero y₁ t₁ h0 ▸ y₁.2)
  obtain ⟨s', hs', hs₂⟩ := hsign t₂ fun h0 => hu₂ <| by
    rw [hzero y₂ t₂ h0]
    exact (hbox y₂ hy₂ t₂ ht₂).2
  have hinU : b '' (G ×ˢ H s) ⊆ U := (hhalf s hs).resolve_right fun hh =>
    hh (mem_image_of_mem b (mk_mem_prod hy₁ ⟨ht₁, hs₁⟩)) (hUW hu₁)
  have houtW : b '' (G ×ˢ H s') ⊆ Wᶜ := (hhalf s' hs').resolve_left fun hh =>
    hu₂ (hUW (hh (mem_image_of_mem b (mk_mem_prod hy₂ ⟨ht₂, hs₂⟩))))
  have hss : s' = -s := by
    have hne : s' ≠ s := fun e => houtW (mem_image_of_mem b (mk_mem_prod hy₁ ⟨ht₁, e ▸ hs₁⟩))
      (hUW hu₁)
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | exact absurd rfl hne | norm_num
  refine ⟨s, by rcases hs with rfl | rfl <;> norm_num, ?_⟩
  filter_upwards [hbox0]
  rintro ⟨y', t⟩ ⟨hy', ht⟩
  rcases lt_trichotomy (s * t) 0 with h0 | h0 | h0
  · refine iff_of_false (houtW (mem_image_of_mem b (mk_mem_prod hy' ⟨ht, ?_⟩))) h0.not_ge
    rw [hss, neg_mul]
    linarith
  · have ht0 : (t : ℝ) = 0 := (mul_eq_zero.1 h0).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
    rw [hzero y' t ht0]
    exact iff_of_true (hbox y' hy' t ht).2 h0.ge
  · exact iff_of_true (hUW (hinU (mem_image_of_mem b (mk_mem_prod hy' ⟨ht, h0⟩)))) h0.le

namespace Crossing

variable {S T O : Set X}

/-- The set `W` is along the part `Q` of the first set and the part `K` of the second on the sides
of their bands given by two signs, and at their common points a quadrant of the tube. -/
structure SeesRegion (C : Crossing S T O) (W Q K : Set X) (εl εr : ℝ) : Prop where
  /-- The side along the first part. -/
  left : ∀ y : (S ∩ O : Set X), (y : X) ∈ Q → ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
    (q.1 : X) ∈ Q → (C.left q ∈ W ↔ 0 ≤ εl * q.2)
  /-- The side along the second part. -/
  right : ∀ y : (T ∩ O : Set X), (y : X) ∈ K → ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
    (q.1 : X) ∈ K → (C.right q ∈ W ↔ 0 ≤ εr * q.2)
  /-- The quadrant at the common points. -/
  tube : ∀ p : (S ∩ T ∩ O : Set X), (p : X) ∈ Q ∩ K →
    ∀ᶠ q in 𝓝 (p, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1), (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)),
      (C.tube q ∈ W ↔ 0 ≤ εl * q.2.1 ∧ 0 ≤ εr * q.2.2) ∧
      (C.tube q ∈ Q ↔ (q.2.1 : ℝ) = 0 ∧ 0 ≤ εr * q.2.2) ∧
      (C.tube q ∈ K ↔ (q.2.2 : ℝ) = 0 ∧ 0 ≤ εl * q.2.1)

variable {C : Crossing S T O} {W Q K : Set X} {εl εr : ℝ}

theorem SeesRegion.flipLeft (h : C.SeesRegion W Q K εl εr) :
    C.flipLeft.SeesRegion W Q K (-εl) εr where
  left y hy := by
    have ht : Tendsto (fun q : (S ∩ O : Set X) × Ioo (-1 : ℝ) 1 => (q.1, negIoo q.2))
        (𝓝 (y, ⟨0, by simp⟩)) (𝓝 (y, ⟨0, by simp⟩)) :=
      (Continuous.prodMk continuous_fst (negIoo.continuous.comp continuous_snd)).tendsto' _ _
        (Prod.ext rfl negIoo_zero)
    filter_upwards [ht.eventually (h.left y hy)] with q hq hqQ
    refine (hq hqQ).trans ?_
    rw [coe_negIoo, neg_mul_comm]
  right := h.right
  tube p hp := by
    have ht : Tendsto (fun q : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
        (q.1, negIoo q.2.1, q.2.2)) (𝓝 (p, ⟨0, by simp⟩, ⟨0, by simp⟩))
        (𝓝 (p, ⟨0, by simp⟩, ⟨0, by simp⟩)) :=
      (continuous_fst.prodMk ((negIoo.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).tendsto' _ _
          (Prod.ext rfl (Prod.ext negIoo_zero rfl))
    filter_upwards [ht.eventually (h.tube p hp)] with q hq
    simp only [coe_negIoo, neg_eq_zero, ← neg_mul_comm] at hq
    exact hq

theorem SeesRegion.swap (h : C.SeesRegion W Q K εl εr) : C.swap.SeesRegion W K Q εr εl where
  left := h.right
  right := h.left
  tube p hp := by
    have hp' : (p : X) ∈ S ∩ T ∩ O := ⟨p.2.1.symm, p.2.2⟩
    have ht : Tendsto (fun q : (T ∩ S ∩ O : Set X) × Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 =>
        ((⟨q.1, q.1.2.1.symm, q.1.2.2⟩ : (S ∩ T ∩ O : Set X)), q.2.2, q.2.1))
        (𝓝 (p, ⟨0, by simp⟩, ⟨0, by simp⟩)) (𝓝 (⟨p, hp'⟩, ⟨0, by simp⟩, ⟨0, by simp⟩)) :=
      (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
        ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))).tendsto'
          _ _ rfl
    filter_upwards [ht.eventually (h.tube ⟨p, hp'⟩ ⟨hp.2, hp.1⟩)] with q hq
    exact ⟨hq.1.trans and_comm, hq.2.2, hq.2.1⟩

/-- The bands can be turned so that the region is on their positive sides. -/
theorem SeesRegion.exists_pos (h : C.SeesRegion W Q K εl εr) (hl : εl = 1 ∨ εl = -1)
    (hr : εr = 1 ∨ εr = -1) :
    ∃ C' ∈ ({C, C.flipLeft, C.flipRight, C.flipLeft.flipRight} : Set (Crossing S T O)),
      C'.SeesRegion W Q K 1 1 := by
  have hflip : ∀ {D : Crossing S T O} {a : ℝ}, D.SeesRegion W Q K a (-1) →
      D.flipRight.SeesRegion W Q K a 1 := fun {D a} hD => by
    have := hD.swap.flipLeft.swap
    rwa [neg_neg] at this
  rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
  · exact ⟨C, .inl rfl, h⟩
  · exact ⟨_, .inr (.inr (.inl rfl)), hflip h⟩
  · refine ⟨_, .inr (.inl rfl), ?_⟩
    simpa using h.flipLeft
  · refine ⟨_, .inr (.inr (.inr rfl)), hflip ?_⟩
    simpa using h.flipLeft

end Crossing

end Canon

end
