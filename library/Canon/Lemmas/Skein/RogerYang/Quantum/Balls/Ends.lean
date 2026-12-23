/-
The two highest ends at a puncture along an isotopy, and the heights of their balls.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Straight
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Heights
import Canon.Lemmas.Skein.RogerYang.Span.StraightenFamily
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Select

/-!
# The two highest ends at a puncture

The height intervals of two ends at one puncture are disjoint, so the order of their centres does
not change along an isotopy, and the two highest ends stay the two highest.  When they are
straight, heights of balls which fit them exist, smoothly in the time.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsTopEnds`: the two highest ends at a puncture.
* `Skein.RogerYang.Quantum.IsTopEnds.of_family`: they stay the highest ones.
* `Skein.RogerYang.Quantum.exists_isPairHeights`: heights fitting two straight highest ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RogerYang

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {v : Sbar} {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ} {χ : OpenPartialHomeomorph Sbar ℂ} {A : ℝ × ℝ → Sbar × ℝ}
  {δ δ' : ℝ} {ζ ζ' : ℂ} {h h' w w' : ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The height of a straight end. -/
theorem Straighten.IsStraightEnd.height_zero (hA : IsStraightEnd χ A δ ζ h w) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (A (0, s)).2 = h + w * s :=
  congrArg Prod.snd (hA.2.2.2 (0, s) ⟨⟨le_rfl, hA.1.1.le⟩, hs⟩).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The data of a straight end are determined by the band. -/
theorem Straighten.IsStraightEnd.data_unique (hA : IsStraightEnd χ A δ ζ h w)
    (hA' : IsStraightEnd χ A δ' ζ' h' w') : ζ = ζ' ∧ h = h' ∧ w = w' := by
  have h1 := (hA.height_zero (s := 1) (by norm_num)).symm.trans
    (hA'.height_zero (by norm_num))
  have h2 := (hA.height_zero (s := -1) (by norm_num)).symm.trans
    (hA'.height_zero (by norm_num))
  refine ⟨?_, by linarith, by linarith⟩
  set d := min δ δ'
  have hd : 0 < d := lt_min hA.1.1 hA'.1.1
  have hp : ∀ D, d ≤ D → ((d, 0) : ℝ × ℝ) ∈ endRect D := fun D hD =>
    ⟨⟨hd.le, hD⟩, by norm_num, zero_le_one⟩
  obtain ⟨t, e⟩ := hA.2.2.2 _ (hp δ (min_le_left _ _))
  obtain ⟨t', e'⟩ := hA'.2.2.2 _ (hp δ' (min_le_right _ _))
  have := χ.symm.injOn t t' (congrArg Prod.fst (e.symm.trans e'))
  simpa [straightFst, hd.ne'] using this

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The centre of a straight end. -/
theorem Straighten.IsStraightEnd.endCentre_eq {e : Bool}
    (hA : IsStraightEnd χ (A ∘ endFlip e) δ ζ h w) : endCentre A e = h := by
  have h1 : (A (endFlip e (0, 1))).2 = h + w * 1 := hA.height_zero (by norm_num)
  have h2 : (A (endFlip e (0, -1))).2 = h + w * -1 := hA.height_zero (by norm_num)
  rw [endCentre, h1, h2]
  ring

/-- A straight end in a chart centred at `v` lies over `v`. -/
theorem Straighten.IsStraightEnd.endPoint_eq {e : Bool} (hχ : IsEndChart V χ v)
    (hA : IsStraightEnd χ (A ∘ endFlip e) δ ζ h w) : endPoint A e = v := by
  obtain ⟨-, h0⟩ := hA.2.2.2 (0, 0) ⟨⟨le_rfl, hA.1.1.le⟩, by norm_num, zero_le_one⟩
  refine (congrArg Prod.fst h0).trans ?_
  simp only [straightFst, zero_smul]
  rw [← hχ.map_self, χ.left_inv hχ.mem_source]

namespace Quantum

/-- The ends `q₁` and `q₂` lie over `v`, with decreasing centres, and every other end over `v`
has a smaller centre. -/
structure IsTopEnds (v : Sbar) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (q₁ q₂ : Fin m × Bool) : Prop where
  endPoint_upper : endPoint (a q₁.1) q₁.2 = v
  endPoint_lower : endPoint (a q₂.1) q₂.2 = v
  lt : endCentre (a q₂.1) q₂.2 < endCentre (a q₁.1) q₁.2
  below : ∀ q : Fin m × Bool, endPoint (a q.1) q.2 = v →
    q = q₁ ∨ q = q₂ ∨ endCentre (a q.1) q.2 < endCentre (a q₂.1) q₂.2

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The two highest ends are determined. -/
theorem IsTopEnds.unique {q₁ q₂ q₁' q₂' : Fin m × Bool} (h : IsTopEnds v a q₁ q₂)
    (h' : IsTopEnds v a q₁' q₂') : q₁' = q₁ ∧ q₂' = q₂ := by
  have h1 := h.lt
  have h2 := h'.lt
  rcases h.below q₁' h'.endPoint_upper with rfl | rfl | e1
  · rcases h.below q₂' h'.endPoint_lower with rfl | rfl | e2
    · exact absurd h2 (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · rcases h'.below q₂ h.endPoint_lower with rfl | rfl | e3
      · exact absurd h1 (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd (e2.trans e3) (lt_irrefl _)
  all_goals
    rcases h'.below q₁ h.endPoint_upper with rfl | rfl | e4
    all_goals exfalso; linarith

/-- The point of the end `q` at the height parameter `s`. -/
theorem fst_apply_end (hP : IsLinkParam V c a) (q : Fin m × Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : (a q.1 (endFlip q.2 (0, s))).1 = endPoint (a q.1) q.2 :=
  Merge.endPoint_vertical (hP.2.2.2.2.2.2.1 q.1) q.2 hs

/-- The heights of two different ends at one puncture are in one order. -/
theorem height_lt_height (hP : IsLinkParam V c a) {q q' : Fin m × Bool}
    (hv : endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2)
    (hlt : endCentre (a q.1) q.2 < endCentre (a q'.1) q'.2) {s s' : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hs' : s' ∈ Icc (-1 : ℝ) 1) :
    (a q.1 (endFlip q.2 (0, s))).2 < (a q'.1 (endFlip q'.2 (0, s'))).2 := by
  have hne : q ≠ q' := fun e => hlt.ne (by rw [e])
  have hcq : ∀ r : Fin m × Bool,
      ContinuousOn (fun s => (a r.1 (endFlip r.2 (0, s))).2) (Icc (-1) 1) := fun r =>
    continuous_snd.comp_continuousOn ((hP.isArcParam r.1).contMDiffOn.continuousOn.comp
      ((contDiff_endFlip r.2).continuous.comp (Continuous.prodMk_right 0)).continuousOn
      fun s hs => endFlip_zero_mem_bandRect r.2 hs)
  set f : ℝ × ℝ → ℝ := fun p =>
    (a q'.1 (endFlip q'.2 (0, p.2))).2 - (a q.1 (endFlip q.2 (0, p.1))).2 with hf
  have hfc : ContinuousOn f (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
    ((hcq q').comp continuous_snd.continuousOn fun p hp => hp.2).sub
      ((hcq q).comp continuous_fst.continuousOn fun p hp => hp.1)
  have hf0 : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f p ≠ 0 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ e
    obtain ⟨h1, h2⟩ := hP.2.2.2.2.1 q.1 q'.1 _ (endFlip_zero_mem_bandRect q.2 hx) _
      (endFlip_zero_mem_bandRect q'.2 hy)
      (Prod.ext ((fst_apply_end hP q hx).trans (hv.trans (fst_apply_end hP q' hy).symm))
        (sub_eq_zero.1 e).symm)
    refine hne (Prod.ext h1 ?_)
    have h3 := congrArg Prod.fst h2
    generalize q.2 = b, q'.2 = b' at h3 ⊢
    cases b <;> cases b' <;> simp [endFlip] at h3 ⊢
  have hcon : IsPreconnected (f '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image f hfc
  have h0 : (0 : ℝ) ∉ f '' (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun ⟨p, hp, e⟩ => hf0 p hp e
  by_contra hcontra
  have hle : f (s, s') ≤ 0 := by simpa [hf] using sub_nonpos.2 (not_lt.1 hcontra)
  have hpos : 0 < f (1, 1) ∨ 0 < f (-1, -1) := by
    rw [endCentre, endCentre] at hlt
    simp only [hf]
    by_contra h2
    rw [not_or, not_lt, not_lt] at h2
    linarith [h2.1, h2.2]
  rcases hpos with hpos | hpos
  · exact h0 (hcon.ordConnected.out (mem_image_of_mem f (mk_mem_prod hs hs'))
      (mem_image_of_mem f (mk_mem_prod (by norm_num) (by norm_num))) ⟨hle, hpos.le⟩)
  · exact h0 (hcon.ordConnected.out (mem_image_of_mem f (mk_mem_prod hs hs'))
      (mem_image_of_mem f (mk_mem_prod (by norm_num) (by norm_num))) ⟨hle, hpos.le⟩)

/-- Different ends at one puncture have different centres. -/
theorem eq_of_endCentre_eq (hP : IsLinkParam V c a) {q q' : Fin m × Bool}
    (hv : endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2)
    (he : endCentre (a q.1) q.2 = endCentre (a q'.1) q'.2) : q = q' := by
  have hzero : ∀ r : Fin m × Bool, ∃ s ∈ Icc (-1 : ℝ) 1,
      (a r.1 (endFlip r.2 (0, s))).2 = endCentre (a r.1) r.2 := fun r => by
    have hc : ContinuousOn (fun s => (a r.1 (endFlip r.2 (0, s))).2) (Icc (-1) 1) :=
      continuous_snd.comp_continuousOn ((hP.isArcParam r.1).contMDiffOn.continuousOn.comp
        ((contDiff_endFlip r.2).continuous.comp (Continuous.prodMk_right 0)).continuousOn
        fun s hs => endFlip_zero_mem_bandRect r.2 hs)
    refine (isPreconnected_Icc.image _ hc).ordConnected.uIcc_subset
      (mem_image_of_mem _ (left_mem_Icc.2 (by norm_num)))
      (mem_image_of_mem _ (right_mem_Icc.2 (by norm_num))) ?_
    rw [endCentre, mem_uIcc]
    rcases le_total (a r.1 (endFlip r.2 (0, -1))).2 (a r.1 (endFlip r.2 (0, 1))).2 with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, es⟩ := hzero q
  obtain ⟨s', hs', es'⟩ := hzero q'
  obtain ⟨h1, h2⟩ := hP.2.2.2.2.1 q.1 q'.1 _ (endFlip_zero_mem_bandRect q.2 hs) _
    (endFlip_zero_mem_bandRect q'.2 hs')
    (Prod.ext ((fst_apply_end hP q hs).trans (hv.trans (fst_apply_end hP q' hs').symm))
      (es.trans (he.trans es'.symm)))
  refine Prod.ext h1 ?_
  have h3 := congrArg Prod.fst h2
  generalize q.2 = b, q'.2 = b' at h3 ⊢
  cases b <;> cases b' <;> simp [endFlip] at h3 ⊢

section Family

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {cf : ℝ → Fin n → ℝ × ℝ → Sbar × ℝ}
  {af : ℝ → Fin m → ℝ × ℝ → Sbar × ℝ} {q₁ q₂ : Fin m × Bool}

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The height of a point of an end depends continuously on the time. -/
theorem continuous_height_end (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) cf af)
    (q : Fin m × Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    Continuous fun u => (af u q.1 (endFlip q.2 (0, s))).2 :=
  continuous_snd.comp ((hd.2 q.1).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, endFlip_zero_mem_bandRect q.2 hs⟩)

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- **The two highest ends stay the highest ones along an isotopy.** -/
theorem IsTopEnds.of_family (hV : V.Finite)
    (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) cf af)
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (cf u) (af u)) (h : IsTopEnds v (af 0) q₁ q₂)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsTopEnds v (af u) q₁ q₂ := by
  have hpt := fun τ hτ => endPoint_eq_of_finite hV hd hl (τ := τ) hτ
  -- the order of two centres at `v` does not change
  have hord : ∀ q q' : Fin m × Bool, endPoint (af 0 q.1) q.2 = v → endPoint (af 0 q'.1) q'.2 = v →
      endCentre (af 0 q.1) q.2 < endCentre (af 0 q'.1) q'.2 →
      endCentre (af u q.1) q.2 < endCentre (af u q'.1) q'.2 := by
    intro q q' hq hq' hlt
    set f := fun τ => endCentre (af τ q'.1) q'.2 - endCentre (af τ q.1) q.2
    have hc : Continuous f := by
      have := fun (r : Fin m × Bool) => ((continuous_height_end hd r (s := 1) (by norm_num)).add
        (continuous_height_end hd r (s := -1) (by norm_num))).div_const (2 : ℝ)
      exact (this q').sub (this q)
    by_contra hcon
    have hfu : f u ≤ 0 := sub_nonpos.2 (not_lt.1 hcon)
    have hf0 : 0 ≤ f 0 := (sub_pos.2 hlt).le
    obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' hu.1 hc.continuousOn ⟨hfu, hf0⟩
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hu.2⟩
    have hτ' : endCentre (af τ q'.1) q'.2 = endCentre (af τ q.1) q.2 := sub_eq_zero.1 hτ0
    have e := eq_of_endCentre_eq (hl τ hτI)
      (((hpt τ hτI q'.1 q'.2).trans hq').trans ((hpt τ hτI q.1 q.2).trans hq).symm) hτ'
    exact hlt.ne (by rw [e])
  refine ⟨(hpt u hu _ _).trans h.endPoint_upper, (hpt u hu _ _).trans h.endPoint_lower,
    hord _ _ h.endPoint_lower h.endPoint_upper h.lt, fun q hq => ?_⟩
  have hq0 := (hpt u hu q.1 q.2).symm.trans hq
  rcases h.below q hq0 with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (hord q q₂ hq0 h.endPoint_lower e))

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- A point of an arc over `v` is on one of the two highest ends or not above an end below them. -/
theorem IsTopEnds.cases_of_fst_eq {cu : Fin n → ℝ × ℝ → Sbar × ℝ}
    {au : Fin m → ℝ × ℝ → Sbar × ℝ} (hP : IsLinkParam V cu au) (hv : v ∈ V)
    (h : IsTopEnds v au q₁ q₂) {k : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hpv : (au k p).1 = v) :
    (k = q₁.1 ∧ (endFlip q₁.2 p).1 = 0) ∨ (k = q₂.1 ∧ (endFlip q₂.2 p).1 = 0) ∨
      ∃ q : Fin m × Bool, q ≠ q₁ ∧ q ≠ q₂ ∧ endPoint (au q.1) q.2 = v ∧
        (au k p).2 ≤ (au q.1 (endFlip q.2 (0, 1))).2 := by
  obtain ⟨e, he, hpe⟩ := Merge.exists_end_of_mem hP hp (hpv ▸ hv)
  have hzero : (endFlip e p).1 = 0 := by rw [he, endFlip_endFlip]
  by_cases h1 : (k, e) = q₁
  · subst h1; exact Or.inl ⟨rfl, hzero⟩
  by_cases h2 : (k, e) = q₂
  · subst h2; exact Or.inr (Or.inl ⟨rfl, hzero⟩)
  refine Or.inr (Or.inr ⟨(k, e), h1, h2, hpe.symm.trans hpv, ?_⟩)
  rw [he]
  have hmono := (hP.isArcParam k).strictMonoOn
  cases e
  · exact (hmono 0 (Or.inl rfl)).monotoneOn hp.2 (right_mem_Icc.2 (by norm_num)) hp.2.2
  · simpa [endFlip] using
      (hmono 1 (Or.inr rfl)).monotoneOn hp.2 (right_mem_Icc.2 (by norm_num)) hp.2.2

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- **Heights fitting two straight highest ends**, with a lower bound at the bottom. -/
theorem exists_isPairHeights (hV : V.Finite) (hv : v ∈ V)
    (hd : IsSmoothBandDeformation ((𝓡 2).prod 𝓘(ℝ, ℝ)) cf af)
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (cf u) (af u))
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, IsTopEnds v (af u) q₁ q₂) {m₁ w₁ m₂ w₂ : ℝ → ℝ}
    (hm₁ : ContDiff ℝ ∞ m₁) (hw₁ : ContDiff ℝ ∞ w₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hw₂ : ContDiff ℝ ∞ w₂)
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < w₁ u ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (af u q₁.1 (endFlip q₁.2 (0, s))).2 = m₁ u + w₁ u * s)
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, 0 < w₂ u ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (af u q₂.1 (endFlip q₂.2 (0, s))).2 = m₂ u + w₂ u * s) :
    ∃ H : ℝ → ℝ → ℝ, IsPairHeights v af q₁.1 q₂.1 q₁.2 q₂.2 m₁ w₁ m₂ w₂ H ∧
      ∀ u ∈ Icc (0 : ℝ) 1, m₂ u - w₂ u - (4 * w₂ u + 2) / 4 ≤ H u (-3) := by
  have hpt := fun τ hτ => endPoint_eq_of_finite hV hd hl (τ := τ) hτ
  let P : ℝ → ℝ → Prop := fun ε u =>
    ε * (4 * (w₁ u + w₂ u) + 2) < (m₁ u - w₁ u) - (m₂ u + w₂ u) ∧
      ∀ q : Fin m × Bool, q ≠ q₁ → q ≠ q₂ → endPoint (af 0 q.1) q.2 = v →
        (af u q.1 (endFlip q.2 (0, 1))).2 < m₂ u - w₂ u - ε * (4 * w₂ u + 2)
  have hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u), P p.1 p.2 := by
    intro u hu
    have hP := hl u hu
    have hgap : 0 * (4 * (w₁ u + w₂ u) + 2) < (m₁ u - w₁ u) - (m₂ u + w₂ u) := by
      have := height_lt_height hP ((ht u hu).endPoint_lower.trans (ht u hu).endPoint_upper.symm)
        (ht u hu).lt (s := 1) (s' := -1) (by norm_num) (by norm_num)
      rw [(h₂ u hu).2 1 (by norm_num), (h₁ u hu).2 (-1) (by norm_num)] at this
      linarith
    have h1 := hm₁.continuous
    have h2 := hw₁.continuous
    have h3 := hm₂.continuous
    have h4 := hw₂.continuous
    have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
        p.1 * (4 * (w₁ p.2 + w₂ p.2) + 2) < (m₁ p.2 - w₁ p.2) - (m₂ p.2 + w₂ p.2) :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hgap
    have hev2 : ∀ q : Fin m × Bool, ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
        q ≠ q₁ → q ≠ q₂ → endPoint (af 0 q.1) q.2 = v → (af p.2 q.1 (endFlip q.2 (0, 1))).2 <
          m₂ p.2 - w₂ p.2 - p.1 * (4 * w₂ p.2 + 2) := fun q => by
      by_cases hq : q ≠ q₁ ∧ q ≠ q₂ ∧ endPoint (af 0 q.1) q.2 = v
      · obtain ⟨n1, n2, hq0⟩ := hq
        have hqv : endPoint (af u q.1) q.2 = v := (hpt u hu _ _).trans hq0
        have hlt := (((ht u hu).below q hqv).resolve_left n1).resolve_left n2
        have := height_lt_height hP (hqv.trans (ht u hu).endPoint_lower.symm) hlt
          (s := 1) (s' := -1) (by norm_num) (by norm_num)
        rw [(h₂ u hu).2 (-1) (by norm_num)] at this
        have hc : Continuous fun p : ℝ × ℝ => (af p.2 q.1 (endFlip q.2 (0, 1))).2 :=
          (continuous_height_end hd q (by norm_num)).comp continuous_snd
        filter_upwards [(isOpen_lt hc (by fun_prop :
          Continuous fun p : ℝ × ℝ => m₂ p.2 - w₂ p.2 - p.1 * (4 * w₂ p.2 + 2))).mem_nhds
            (by simp only [mem_ofPred_eq]; linarith)] with p hp _ _ _
        exact hp
      · exact Eventually.of_forall fun p n1 n2 h0 => absurd ⟨n1, n2, h0⟩ hq
    filter_upwards [hev1, eventually_all.2 hev2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  obtain ⟨ε, hεP, hε'⟩ := (((isCompact_Icc.eventually_forall_of_forall_eventually hloc).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  have hbot : ∀ u ∈ Icc (0 : ℝ) 1, m₂ u - w₂ u - ε * (4 * w₂ u + 2) ≤
      twoHeights ε (m₁ u) (w₁ u) (m₂ u) (w₂ u) (-3) := fun u hu =>
    (twoHeights_mem hε'.1 hε'.2 (h₁ u hu).1 (h₂ u hu).1 (hεP u hu).1.le
      (left_mem_Icc.2 (by norm_num))).1
  refine ⟨fun u z => twoHeights ε (m₁ u) (w₁ u) (m₂ u) (w₂ u) z, ⟨?_, fun u hu z =>
    deriv_twoHeights_pos hε'.1 hε'.2 (h₁ u hu).1 (h₂ u hu).1 (hεP u hu).1.le z,
    fun u _ s hs => twoHeights_upper hε'.1 hε'.2 (abs_le.2 hs),
    fun u _ s hs => twoHeights_lower hε'.1 hε'.2 (abs_le.2 hs), fun u hu k p hp hpv => ?_⟩,
    fun u hu => le_trans (by nlinarith [hε'.2, (h₂ u hu).1]) (hbot u hu)⟩
  · exact contDiff_twoHeights ε (hm₁.comp contDiff_fst) (hw₁.comp contDiff_fst)
      (hm₂.comp contDiff_fst) (hw₂.comp contDiff_fst) contDiff_snd
  · rcases (ht u hu).cases_of_fst_eq (hl u hu) hv hp hpv with e | e | ⟨q, n1, n2, hqv, hle⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · refine Or.inr (Or.inr (hle.trans_lt (((hεP u hu).2 q n1 n2
        ((hpt u hu _ _).symm.trans hqv)).trans_le ?_)))
      exact hbot u hu

end Family

end Quantum

end Skein.RogerYang
