/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Relative.IsoJunctionStrip
import Canon.Lemmas.Skein.Relative.Narrow
import Canon.Skein.BoundaryTangle

/-!
# Bands inside the bands of a relative framed link

Embedded annuli inside the closed bands of a parametrised relative framed link and embedded
rectangles inside its rectangles, with ends on the framed points, parametrise a relative framed
link.

## Main definitions

* `Skein.IsAnnulusIn I A β`: the map `β` parametrises an embedded annulus inside the set `A`.

## Main results

* `Skein.IsRelLinkParam.isCompact_union`: the bands of a relative framed link sweep out a compact
  set.
* `Skein.IsBandFamily.isAnnulusIn_thinBand`: a band made thinner.
* `Skein.IsRelLinkParam.of_subbands`: annuli inside the closed bands and rectangles inside the
  rectangles.
* `Skein.IsRelLinkParam.of_rectMaps`: the rectangles of a relative framed link read through
  embeddings of the parameter rectangle which fix its two ends, together with annuli inside its
  closed bands, parametrise a relative framed link.
* `Skein.ArcUnit.isRelLinkParam_of_rectMaps`: the same with the closed bands themselves.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The set swept out by the bands of a parametrisation of a relative framed link is compact. -/
theorem IsRelLinkParam.isCompact_union [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ}
    {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsCompact (bandSet b ∪ arcSet a) := by
  have h1 : IsCompact (bandSet b) := by
    rw [bandSet_eq_iUnion]
    exact isCompact_iUnion fun i => h.1.isCompact_band i
  have h2 : arcSet a = ⋃ j, a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    ext x
    simp only [arcSet, mem_ofPred_eq, mem_iUnion, mem_image, mem_prod, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
      exact ⟨j, s, t, ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩
    · rintro ⟨j, s, t, ⟨⟨hs0, hs1⟩, ht⟩, rfl⟩
      exact ⟨j, s, t, hs0, hs1, abs_le.2 ht, rfl⟩
  refine h1.union ?_
  rw [h2]
  exact isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn

/-- The map `β` parametrises an embedded annulus inside the set `A`: it has period `1` in the
first variable, its differential is injective at the points of the strip `ℝ × [-1, 1]`, two
points of the strip have the same image only if they have the same second coordinate and first
coordinates differing by an integer, and the strip is mapped into `A`. -/
structure IsAnnulusIn (I : ModelWithCorners ℝ E H) (A : Set W) (β : ℝ × ℝ → W) : Prop where
  /-- The period in the first variable. -/
  periodic : ∀ s t, β (s + 1, t) = β (s, t)
  /-- The differential is injective along the strip. -/
  injective_mfderiv : ∀ s t, |t| ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s, t))
  /-- Injectivity on the strip, up to the period. -/
  eq_of_apply_eq : ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → β (s, t) = β (s', t') →
    t = t' ∧ ∃ k : ℤ, s' = s + k
  /-- The strip is mapped into `A`. -/
  mem : ∀ s t, |t| ≤ 1 → β (s, t) ∈ A

variable {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The first stage.**  A band of a family of annuli after the change of the width variable
`Skein.KRel.liftLevel` is an embedded annulus inside the band. -/
theorem IsBandFamily.isAnnulusIn_liftLevel (hb : IsBandFamily I b) (i : Fin n) {η c v : ℝ}
    (hη : 0 < η) (hη1 : η < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IsAnnulusIn I (band b i) fun p => b i (liftLevel η c v p) := by
  have hr := liftLevel_slope_pos hη hc hv
  have habs : ∀ {t : ℝ}, |t| ≤ 1 → |v * (1 - η / 2) + ((1 - v) * c + v * (η / 8)) * t| ≤ 1 :=
    fun ht => abs_liftLevel_snd_le hη hη1 hc hc1 hv ht
  have heq : ∀ (s : ℝ) {t : ℝ}, |t| ≤ 1 → liftLevel η c v (s, t) =
      (s, v * (1 - η / 2) + ((1 - v) * c + v * (η / 8)) * t) := fun s t ht =>
    liftLevel_of_abs_le η c v (p := (s, t)) (ht.trans (by norm_num))
  refine ⟨fun s t => ?_, fun s t ht => ?_, fun s t s' t' ht ht' h => ?_, fun s t ht => ?_⟩
  · exact hb.2.1 i s _
  · have hev : (fun p => b i (liftLevel η c v p)) =ᶠ[𝓝 (s, t)]
        fun q => b i (widthAffine (v * (1 - η / 2)) ((1 - v) * c + v * (η / 8)) q) :=
      (liftLevel_eventuallyEq η c v (p := (s, t)) ht).fun_comp (b i)
    rw [hev.mfderiv_eq]
    exact injective_mfderiv_comp_widthAffine (hb.1 i) _ hr.ne' (s, t)
      (hb.2.2.1 i s _ (habs ht))
  · simp only [heq s ht, heq s' ht'] at h
    obtain ⟨-, h2, h3⟩ := hb.2.2.2.1 i i s _ s' _ (habs ht) (habs ht') h
    exact ⟨mul_left_cancel₀ hr.ne' (add_left_cancel h2), h3⟩
  · simp only [heq s ht]
    exact ⟨_, ⟨mem_univ _, abs_le.1 (habs ht)⟩, rfl⟩

/-- A band of a family of annuli made thinner is an embedded annulus inside the band. -/
theorem IsBandFamily.isAnnulusIn_thinBand (hb : IsBandFamily I b) (i : Fin n) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) : IsAnnulusIn I (band b i) (Skein.thinBand c b i) := by
  have h1 := hb.isAnnulusIn_liftLevel i (η := 1 / 2) (by norm_num) (by norm_num) hc hc1 (v := 0)
    ⟨le_rfl, zero_le_one⟩
  have h2 : (fun p => b i (liftLevel (1 / 2) c 0 p)) = Skein.thinBand c b i := by
    funext p
    rw [liftLevel_zero]
    exact (thinBand_apply c b i p.1 p.2).symm
  rwa [h2] at h1

variable [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- **Bands inside the bands of a relative framed link.**  Let `(b, a)` parametrise a relative
framed link.  Embedded annuli `β i` inside different closed bands of it, together with embedded
rectangles `α j` inside different rectangles of it which meet the boundary of the region exactly
in their two ends, the ends being framed points and every framed point being an end, parametrise
a relative framed link. -/
theorem IsRelLinkParam.of_subbands (h : IsRelLinkParam I N ξ b a) {σ : Fin n' → Fin n}
    {τ : Fin m' → Fin m} (hσ : Injective σ) (hτ : Injective τ) {β : Fin n' → ℝ × ℝ → W}
    {α : Fin m' → ℝ × ℝ → W} (hβsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (β i))
    (hβ : ∀ i, IsAnnulusIn I (band b (σ i)) (β i))
    (hαsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (α j) bandRect)
    (hαd : ∀ j, ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (α j) bandRect p))
    (hαinj : ∀ j, InjOn (α j) bandRect)
    (hαmem : ∀ j, ∀ p ∈ bandRect, α j p ∈ a (τ j) '' bandRect)
    (hαB : ∀ j, ∀ p ∈ bandRect, α j p ∈ regionBoundary I N ↔ p.1 = 0 ∨ p.1 = 1)
    (hαξ : ∀ j, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1, α j (0, t) = ξ i (-t) ∧ α j (1, t) = ξ i' t)
    (hξ : ∀ i, ∃ j, α j (0, 0) = ξ i 0 ∨ α j (1, 0) = ξ i 0) :
    IsRelLinkParam I N ξ β α := by
  obtain ⟨hb, hbN, -, -, ha5, ha6, ha7, -, -⟩ := h
  have hbandmem : ∀ i s t, |t| ≤ 1 → ∃ s₀ t₀, |t₀| ≤ 1 ∧ b (σ i) (s₀, t₀) = β i (s, t) := by
    intro i s t ht
    obtain ⟨q, hq, hq'⟩ := (hβ i).mem s t ht
    exact ⟨q.1, q.2, abs_le.2 hq.2, hq'⟩
  refine ⟨⟨hβsm, fun i => (hβ i).periodic, fun i => (hβ i).injective_mfderiv, ?_, ?_⟩, ?_, hαsm,
    hαd, ?_, ?_, ?_, hαξ, hξ⟩
  · intro i j s t s' t' ht ht' heq
    obtain ⟨s₀, t₀, ht₀, h0⟩ := hbandmem i s t ht
    obtain ⟨s₁, t₁, ht₁, h1⟩ := hbandmem j s' t' ht'
    have hij : i = j :=
      hσ (hb.2.2.2.1 _ _ s₀ t₀ s₁ t₁ ht₀ ht₁ (h0.trans (heq.trans h1.symm))).1
    subst hij
    exact ⟨rfl, (hβ i).eq_of_apply_eq s t s' t' ht ht' heq⟩
  · intro i s t ht
    obtain ⟨s₀, t₀, ht₀, h0⟩ := hbandmem i s t ht
    rw [← h0]
    exact hb.2.2.2.2 _ s₀ t₀ ht₀
  · intro i s t ht
    obtain ⟨s₀, t₀, ht₀, h0⟩ := hbandmem i s t ht
    rw [← h0]
    exact hbN _ s₀ t₀ ht₀
  · intro j j' p hp p' hp' heq
    obtain ⟨q, hq, hq'⟩ := hαmem j p hp
    obtain ⟨q₁, hq₁, hq₁'⟩ := hαmem j' p' hp'
    have hjj : j = j' := hτ (ha5 _ _ q hq q₁ hq₁ (hq'.trans (heq.trans hq₁'.symm))).1
    subst hjj
    exact ⟨rfl, hαinj j hp hp' heq⟩
  · intro i j s t ht p hp heq
    obtain ⟨s₀, t₀, ht₀, h0⟩ := hbandmem i s t ht
    obtain ⟨q, hq, hq'⟩ := hαmem j p hp
    exact ha6 _ _ s₀ t₀ ht₀ q hq (h0.trans (heq.trans hq'.symm))
  · intro j p hp
    obtain ⟨q, hq, hq'⟩ := hαmem j p hp
    exact ⟨hq' ▸ (ha7 _ q hq).1, hαB j p hp⟩

/-- **Rectangles read through embeddings of the parameter rectangle.**  Let `(b, a)` parametrise
a relative framed link.  Embedded annuli `β i` inside different closed bands of it, together with
maps `α j` which on the rectangle `[0, 1] × [-1, 1]` are the rectangles `a (τ j)` read through
smooth embeddings `ρ j` of the rectangle into itself which fix the points of its two ends,
parametrise a relative framed link. -/
theorem IsRelLinkParam.of_rectMaps (h : IsRelLinkParam I N ξ b a) {σ : Fin n' → Fin n}
    (τ : Fin m' ≃ Fin m) (hσ : Injective σ) {β : Fin n' → ℝ × ℝ → W}
    (hβsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (β i))
    (hβ : ∀ i, IsAnnulusIn I (band b (σ i)) (β i)) {α : Fin m' → ℝ × ℝ → W}
    {ρ : Fin m' → ℝ × ℝ → ℝ × ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hmaps : ∀ j, MapsTo (ρ j) bandRect bandRect) (hinj : ∀ j, InjOn (ρ j) bandRect)
    (hd : ∀ j, ∀ p ∈ bandRect, Injective (fderiv ℝ (ρ j) p))
    (hend : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → ρ j p = p)
    (hα : ∀ j, ∀ p ∈ bandRect, α j p = a (τ j) (ρ j p)) : IsRelLinkParam I N ξ β α := by
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ bandRect := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ bandRect := fun t ht =>
    ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, α j (0, t) = a (τ j) (0, t) := fun j t ht => by
    rw [hα j _ (h0 t ht), hend j _ (h0 t ht) (Or.inl rfl)]
  have hα1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, α j (1, t) = a (τ j) (1, t) := fun j t ht => by
    rw [hα j _ (h1 t ht), hend j _ (h1 t ht) (Or.inr rfl)]
  refine h.of_subbands hσ τ.injective hβsm hβ (fun j => ?_) (fun j p hp => ?_) (fun j => ?_)
    (fun j p hp => ?_) (fun j p hp => ?_) (fun j => ?_) (fun i => ?_)
  · exact ((h.2.2.1 (τ j)).comp (hρ j).contMDiff.contMDiffOn (hmaps j)).congr (hα j)
  · rw [mfderivWithin_congr_of_mem (hα j) hp]
    exact injective_mfderivWithin_comp (h.2.2.1 (τ j))
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) (hmaps j) hp
      ((hρ j).differentiable (by simp) p) (hd j p hp) (h.2.2.2.1 (τ j) _ (hmaps j hp))
  · intro p hp p' hp' heq
    rw [hα j p hp, hα j p' hp'] at heq
    exact hinj j hp hp' (h.2.2.2.2.1 (τ j) (τ j) _ (hmaps j hp) _ (hmaps j hp') heq).2
  · exact ⟨ρ j p, hmaps j hp, (hα j p hp).symm⟩
  · rw [hα j p hp, (h.2.2.2.2.2.2.1 (τ j) _ (hmaps j hp)).2]
    constructor
    · intro hρ0
      have h2 : ρ j (ρ j p) = ρ j p := hend j _ (hmaps j hp) hρ0
      rwa [hinj j (hmaps j hp) hp h2] at hρ0
    · intro hp0
      rwa [hend j p hp hp0]
  · obtain ⟨i, i', hii⟩ := h.2.2.2.2.2.2.2.1 (τ j)
    exact ⟨i, i', fun t ht => by rw [hα0 j t ht, hα1 j t ht]; exact hii t ht⟩
  · obtain ⟨j₀, hj₀⟩ := h.2.2.2.2.2.2.2.2 i
    refine ⟨τ.symm j₀, ?_⟩
    rw [hα0 _ 0 hz, hα1 _ 0 hz, Equiv.apply_symm_apply]
    exact hj₀

/-- The rectangles of a relative framed link read through embeddings of the parameter rectangle
which fix its two ends parametrise, with the same closed bands, a relative framed link. -/
theorem ArcUnit.isRelLinkParam_of_rectMaps (h : IsRelLinkParam I N ξ b a) {α : Fin m → ℝ × ℝ → W}
    {ρ : Fin m → ℝ × ℝ → ℝ × ℝ} (hρ : ∀ j, ContDiff ℝ ∞ (ρ j))
    (hmaps : ∀ j, MapsTo (ρ j) bandRect bandRect) (hinj : ∀ j, InjOn (ρ j) bandRect)
    (hd : ∀ j, ∀ p ∈ bandRect, Function.Injective (fderiv ℝ (ρ j) p))
    (hend : ∀ j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → ρ j p = p)
    (hα : ∀ j, ∀ p ∈ bandRect, α j p = a j (ρ j p)) : IsRelLinkParam I N ξ b α := by
  refine h.of_rectMaps (Equiv.refl (Fin m)) (σ := id) Function.injective_id h.1.1 (fun i => ?_)
    hρ hmaps hinj hd hend hα
  have h1 := h.1.isAnnulusIn_thinBand i one_pos le_rfl
  rwa [thinBand_one] at h1

end Skein
