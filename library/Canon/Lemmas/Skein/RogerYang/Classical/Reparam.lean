/-
Two parametrisations of one generalized framed link of a punctured surface.
-/
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Skein.TanglePieceCount
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Two parametrisations of a generalized framed link

A generalized framed link is recorded by the points of its bands.  Two parametrisations of it
have the same bands up to order, and corresponding bands differ by a change of parameters: a
diffeomorphism of the annulus, or one of the rectangle that maps ends to ends, upwards.  So a
function of the parametrisation that does not see such changes is a function of the link.

## Main statements

* `Skein.RogerYang.IsLinkParam.exists_bijective_band_eq`: the same bands in another order.
* `Skein.RogerYang.IsLinkParam.exists_reparam`: the changes of parameters.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n n' m m' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
  {c' : Fin n' → ℝ × ℝ → Sbar × ℝ} {a' : Fin m' → ℝ × ℝ → Sbar × ℝ}

/-- The bands of a generalized framed link are connected. -/
theorem IsLinkParam.isConnected_tangleBand (h : IsLinkParam V c a) (k : Fin n ⊕ Fin m) :
    IsConnected (tangleBand c a k) := by
  obtain ⟨hc, -, hs, -⟩ := h
  cases k with
  | inl i => exact hc.isConnected_band i
  | inr j =>
    exact (IsConnected.prod (isConnected_Icc zero_le_one) (isConnected_Icc (by norm_num))).image _
      (hs j).continuousOn

/-- The bands of a generalized framed link are pairwise disjoint. -/
theorem IsLinkParam.pairwise_disjoint_tangleBand (h : IsLinkParam V c a) :
    Pairwise (Disjoint on tangleBand c a) := by
  obtain ⟨hc, -, -, -, heq, -, -, -, hd⟩ := h
  have hl : ∀ i j, Disjoint (band c i) (a j '' bandRect) := fun i j => hd.mono
    (fun x hx => (bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i, hx⟩)
    fun x hx => mem_iUnion.2 ⟨j, hx⟩
  intro k k' hkk'
  cases k with
  | inl i =>
    cases k' with
    | inl i' => exact hc.pairwise_disjoint_band fun e => hkk' (congrArg Sum.inl e)
    | inr j' => exact hl i j'
  | inr j =>
    cases k' with
    | inl i' => exact (hl i' j).symm
    | inr j' =>
      refine Set.disjoint_left.2 ?_
      rintro x ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
      exact hkk' (congrArg Sum.inr (heq j' j p' hp' p hp e).1.symm)

variable [T2Space Sbar]

/-- The bands of a generalized framed link are closed. -/
theorem IsLinkParam.isClosed_tangleBand (h : IsLinkParam V c a) (k : Fin n ⊕ Fin m) :
    IsClosed (tangleBand c a k) := by
  obtain ⟨hc, -, hs, -⟩ := h
  cases k with
  | inl i => exact (hc.isCompact_band i).isClosed
  | inr j =>
    exact ((isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
      (hs j).continuousOn).isClosed

/-- Two parametrisations of one generalized framed link have the same bands: the annuli of the
first are the annuli of the second in another order, and likewise the rectangles. -/
theorem IsLinkParam.exists_bijective_band_eq (h : IsLinkParam V c a) (h' : IsLinkParam V c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m'), Bijective π ∧ Bijective ρ ∧
      (∀ i, band c i = band c' (π i)) ∧ ∀ j, a j '' bandRect = a' (ρ j) '' bandRect := by
  rw [bandSystemSet_eq_iUnion_tangleBand, bandSystemSet_eq_iUnion_tangleBand] at hset
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv h.isConnected_tangleBand h.isClosed_tangleBand
    h.pairwise_disjoint_tangleBand h'.isConnected_tangleBand h'.isClosed_tangleBand
    h'.pairwise_disjoint_tangleBand hset
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
  -- an annulus is not a rectangle: it has no point over a puncture
  have hne : ∀ {k₁ k₂ k₃ k₄ : ℕ} {b : Fin k₁ → ℝ × ℝ → Sbar × ℝ}
      {d₀ : Fin k₂ → ℝ × ℝ → Sbar × ℝ} {b₀ : Fin k₃ → ℝ × ℝ → Sbar × ℝ}
      {d : Fin k₄ → ℝ × ℝ → Sbar × ℝ}
      (_ : IsLinkParam V b d₀) (_ : IsLinkParam V b₀ d) (i : Fin k₁) (j : Fin k₄),
      band b i ≠ d j '' bandRect := by
    intro k₁ k₂ k₃ k₄ b d₀ b₀ d hb hd i j heq
    have hmem : d j (0, 0) ∈ band b i := heq ▸ mem_image_of_mem _ h00
    exact hb.2.1 _ ((bandSet_eq_iUnion b).symm ▸ mem_iUnion.2 ⟨i, hmem⟩)
      ((hd.2.2.2.2.2.1 j (0, 0) h00).2 (Or.inl rfl))
  have hl : ∀ i, ∃ i', e (Sum.inl i) = Sum.inl i' := fun i => by
    rcases hk : e (Sum.inl i) with i' | j'
    · exact ⟨i', rfl⟩
    · have h1 := he (Sum.inl i)
      rw [hk] at h1
      exact absurd h1 (hne h h' i j')
  have hr : ∀ j, ∃ j', e (Sum.inr j) = Sum.inr j' := fun j => by
    rcases hk : e (Sum.inr j) with i' | j'
    · have h1 := he (Sum.inr j)
      rw [hk] at h1
      exact absurd h1.symm (hne h' h i' j)
    · exact ⟨j', rfl⟩
  choose π hπ using hl
  choose ρ hρ using hr
  refine ⟨π, ρ, ⟨fun i i₂ hii => ?_, fun i' => ?_⟩, ⟨fun j j₂ hjj => ?_, fun j' => ?_⟩,
    fun i => ?_, fun j => ?_⟩
  · exact Sum.inl_injective (e.injective (by rw [hπ i, hπ i₂, hii]))
  · rcases hk : e.symm (Sum.inl i') with i | j
    · exact ⟨i, Sum.inl_injective (β := Fin m') (by rw [← hπ i, ← hk, e.apply_symm_apply])⟩
    · have h1 := hρ j
      rw [← hk, e.apply_symm_apply] at h1
      exact absurd h1 (by simp)
  · exact Sum.inr_injective (e.injective (by rw [hρ j, hρ j₂, hjj]))
  · rcases hk : e.symm (Sum.inr j') with i | j
    · have h1 := hπ i
      rw [← hk, e.apply_symm_apply] at h1
      exact absurd h1 (by simp)
    · exact ⟨j, Sum.inr_injective (α := Fin n') (by rw [← hρ j, ← hk, e.apply_symm_apply])⟩
  · have h1 := he (Sum.inl i)
    rwa [hπ i] at h1
  · have h1 := he (Sum.inr j)
    rwa [hρ j] at h1

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- **Two parametrisations of one generalized framed link differ by changes of parameters.**  The
bands of the first are the bands of the second in another order, read in other parameters. -/
theorem IsLinkParam.exists_reparam (h : IsLinkParam V c a) (h' : IsLinkParam V c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m') (Φ : Fin n → ℝ × ℝ → ℝ × ℝ)
      (Ψ : Fin m → ℝ × ℝ → ℝ × ℝ), Bijective π ∧ Bijective ρ ∧ (∀ i, IsAnnulusReparam (Φ i)) ∧
      (∀ j, IsRectReparam (Ψ j)) ∧ (∀ i s t, |t| ≤ 1 → c' (π i) (Φ i (s, t)) = c i (s, t)) ∧
      ∀ j, ∀ p ∈ bandRect, a' (ρ j) (Ψ j p) = a j p := by
  obtain ⟨π, ρ, hπ, hρ, hband, hrect⟩ := h.exists_bijective_band_eq h' hset
  obtain ⟨hc, -, hs, himm, heq, hiff, -, hmono, -⟩ := h
  obtain ⟨hc', -, hs', himm', heq', hiff', -, hmono', -⟩ := h'
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- the annuli
  have hann : ∀ i, ∃ Φ : ℝ × ℝ → ℝ × ℝ, IsAnnulusReparam Φ ∧
      ∀ s t, |t| ≤ 1 → c' (π i) (Φ (s, t)) = c i (s, t) := by
    intro i
    obtain ⟨Φ, k, hΦs, hΦk, hΦ⟩ := hc.exists_contDiff_transition hc' (hband i).subset
    refine ⟨Φ, ⟨hΦs, ⟨k, hΦk⟩, fun s t ht => (hΦ s t ht).1, fun s t ht => ?_,
      fun s t s' t' ht ht' k' e => ?_, fun s' t' ht' => ?_⟩, fun s t ht => (hΦ s t ht).2⟩
    · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ Icc (-1 : ℝ) 1) ((s, t) : ℝ × ℝ) :=
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) (s, t)
          ⟨mem_univ _, abs_le.1 ht⟩).uniqueMDiffWithinAt
      have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c' (π i)) (Φ (s, t)) :=
        (hc'.1 (π i)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ (s, t) :=
        hΦs.contMDiff.mdifferentiableAt (by simp)
      have hd3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i) (s, t) :=
        (hc.1 i).mdifferentiableAt (by simp)
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c i)
          (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (c' (π i) ∘ Φ)
            (univ ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
        mfderivWithin_congr (fun p hp => ((hΦ p.1 p.2 (abs_le.2 hp.2)).2).symm)
          ((hΦ s t ht).2).symm
      have hinj := hc.2.2.1 i s t ht
      rw [← mfderivWithin_eq_mfderiv hu hd3, hcongr,
        mfderivWithin_eq_mfderiv hu (hd1.comp (s, t) hd2), mfderiv_comp (s, t) hd1 hd2,
        mfderiv_eq_fderiv] at hinj
      exact Function.Injective.of_comp hinj
    · have h1 : c i (s', t') = c i (s, t) := by
        rw [← (hΦ s' t' ht').2, ← (hΦ s t ht).2, e]
        have h6 : Φ (s, t) + ((k' : ℝ), 0) = ((Φ (s, t)).1 + k', (Φ (s, t)).2) := by
          ext <;> simp
        rw [h6]
        exact apply_add_int_of_periodic (hc'.2.1 (π i)) k' _ _
      obtain ⟨-, h2, h3⟩ := hc.2.2.2.1 i i s t s' t' ht ht' h1.symm
      exact ⟨h2, h3⟩
    · have hmem : c' (π i) (s', t') ∈ band c i := by
        rw [hband i]
        exact ⟨(s', t'), ⟨mem_univ _, abs_le.1 ht'⟩, rfl⟩
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hst⟩ := hmem
      have ht1 := abs_le.2 ht
      obtain ⟨-, h2, k', hk'⟩ := hc'.2.2.2.1 (π i) (π i) (Φ (s, t)).1 (Φ (s, t)).2 s' t'
        (hΦ s t ht1).1 ht' ((hΦ s t ht1).2.trans hst)
      refine ⟨s, t, ht1, -k', Prod.ext ?_ h2⟩
      simp only [Int.cast_neg]
      linarith
  -- the rectangles
  have harc : ∀ j, ∃ Ψ : ℝ × ℝ → ℝ × ℝ, IsRectReparam Ψ ∧
      ∀ p ∈ bandRect, a' (ρ j) (Ψ p) = a j p := by
    intro j
    have hinj' : InjOn (a' (ρ j)) bandRect := fun p hp q hq e =>
      (heq' (ρ j) (ρ j) p hp q hq e).2
    obtain ⟨Ψ, hΨs, hΨm, hΨ⟩ := exists_contDiffOn_rect_transition (hs j) (hs' (ρ j))
      hinj' (himm' (ρ j)) (hrect j).subset
    have hmemr : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, ((t, s) : ℝ × ℝ) ∈ bandRect := by
      rintro t (rfl | rfl) s hs
      · exact ⟨⟨le_rfl, zero_le_one⟩, hs⟩
      · exact ⟨⟨zero_le_one, le_rfl⟩, hs⟩
    have hend : ∀ p ∈ bandRect, ((Ψ p).1 = 0 ∨ (Ψ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1) :=
      fun p hp => (hiff' (ρ j) (Ψ p) (hΨm hp)).symm.trans (by
        rw [hΨ p hp]
        exact hiff j p hp)
    have hfst : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (Ψ (t, s)).1 = (Ψ (t, 0)).1 := by
      intro t ht s hs
      have hc : ContinuousOn (fun s : ℝ => (Ψ (t, s)).1) (Icc (-1 : ℝ) 1) :=
        continuous_fst.comp_continuousOn (hΨs.continuousOn.comp
          (by fun_prop) fun s hs => hmemr t ht s hs)
      refine eq_of_continuousOn_of_forall_exists_intCast isPreconnected_Icc hc
        (fun s hs => ?_) hs h0
      rcases (hend _ (hmemr t ht s hs)).2 ht with h1 | h1
      · exact ⟨0, by simpa using h1⟩
      · exact ⟨1, by simpa using h1⟩
    refine ⟨Ψ, ⟨hΨs, hΨm, fun p hp q hq e => ?_, fun q hq => ?_, fun p hp => ?_, hend, hfst,
      fun t ht s₁ hs₁ s₂ hs₂ hlt => ?_⟩, hΨ⟩
    · exact (heq j j p hp q hq (by rw [← hΨ p hp, ← hΨ q hq, e])).2
    · obtain ⟨p, hp, hpq⟩ : a' (ρ j) q ∈ a j '' bandRect := by
        rw [hrect j]
        exact mem_image_of_mem _ hq
      exact ⟨p, hp, hinj' (hΨm hp) hq ((hΨ p hp).trans hpq)⟩
    · have hu := TangleStack.uniqueMDiffOn_bandRect p hp
      have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a' (ρ j)) bandRect
          (Ψ p) := ((hs' (ρ j)).mdifferentiableOn (by simp)) _ (hΨm hp)
      have hd2 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Ψ bandRect p :=
        ((contMDiffOn_iff_contDiffOn.2 hΨs).mdifferentiableOn (by simp)) p hp
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect p =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a' (ρ j) ∘ Ψ) bandRect p :=
        mfderivWithin_congr (fun x hx => (hΨ x hx).symm) (hΨ p hp).symm
      have hinj := himm j p hp
      rw [hcongr, mfderivWithin_comp p hd1 hd2 hΨm hu, mfderivWithin_eq_fderivWithin] at hinj
      exact Function.Injective.of_comp hinj
    · have ht' : (Ψ (t, 0)).1 ∈ ({0, 1} : Set ℝ) := (hend _ (hmemr t ht 0 h0)).2 ht
      have e1 : Ψ (t, s₁) = ((Ψ (t, 0)).1, (Ψ (t, s₁)).2) := Prod.ext (hfst t ht s₁ hs₁) rfl
      have e2 : Ψ (t, s₂) = ((Ψ (t, 0)).1, (Ψ (t, s₂)).2) := Prod.ext (hfst t ht s₂ hs₂) rfl
      have hlt' := hmono j t ht hs₁ hs₂ hlt
      simp only at hlt'
      rw [← hΨ _ (hmemr t ht s₁ hs₁), ← hΨ _ (hmemr t ht s₂ hs₂), e1, e2] at hlt'
      exact ((hmono' (ρ j) _ ht').lt_iff_lt (hΨm (hmemr t ht s₁ hs₁)).2
        (hΨm (hmemr t ht s₂ hs₂)).2).1 hlt'
  choose Φ hΦ hΦc using hann
  choose Ψ hΨ hΨa using harc
  exact ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩

end Skein.RogerYang
