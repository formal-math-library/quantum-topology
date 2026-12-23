/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bands from local pieces

A band of a normed space is a smooth map of the whole plane `ℝ × ℝ`, but only its values on the
closed strip `ℝ × [-1, 1]` matter.  When a band is put together from pieces (lengthwise pieces of
other bands, strips of standard pictures), the pieces agree on the closed strip only, and say
nothing about how to continue the band smoothly beyond it.  This file shows that this does not
matter: maps of the closed strip which are given, near every cross-section, by a smooth map of
the plane extend to smooth maps of the plane, with the derivatives of the local pieces at the
points of the closed strip.

## Main results

* `Skein.fderiv_eq_of_eqOn_strip`: two maps which agree on a neighbourhood, along the band, of a
  point of the closed strip have the same derivative at this point.
* `Skein.exists_contDiff_eqOn_strip`: a map of the closed strip which is locally, lengthwise,
  the restriction of a smooth map is the restriction of a smooth map.
* `Skein.exists_contDiff_periodic_eqOn_strip`: a smooth map which has period `1` on the closed
  strip agrees on the closed strip with a smooth map which has period `1` everywhere.
* `Skein.exists_isBandFamily_of_local`: a family of maps of the closed strip which have period
  `1`, are locally given by smooth maps with injective derivative, and are jointly injective
  modulo the period, extends to a family of bands.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two maps which agree on a neighbourhood, along the band, of a point of the closed strip
`|t| ≤ 1` have the same derivative at this point: the closed strip is a set of unique
differentiability. -/
theorem fderiv_eq_of_eqOn_strip {f g : ℝ × ℝ → V} {s t : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 s)
    (ht : |t| ≤ 1) (hf : DifferentiableAt ℝ f (s, t)) (hg : DifferentiableAt ℝ g (s, t))
    (h : ∀ s' ∈ U, ∀ t', |t'| ≤ 1 → f (s', t') = g (s', t')) :
    fderiv ℝ f (s, t) = fderiv ℝ g (s, t) := by
  obtain ⟨W, hWU, hW, hsW⟩ := mem_nhds_iff.1 hU
  have hud : UniqueDiffWithinAt ℝ (W ×ˢ Icc (-1 : ℝ) 1) (s, t) :=
    (hW.uniqueDiffWithinAt hsW).prod (uniqueDiffOn_Icc (by norm_num) t (abs_le.1 ht))
  rw [← hf.fderivWithin hud, ← hg.fderivWithin hud]
  exact fderivWithin_congr (fun p hp => h p.1 (hWU hp.1) p.2 (abs_le.2 hp.2)) (h s (hWU hsW) t ht)

/-- A map of the closed strip which is, near every cross-section, the restriction of a smooth
map of the plane is the restriction of a smooth map of the plane: the local maps are patched by
a partition of unity in the lengthwise variable. -/
theorem exists_contDiff_eqOn_strip (F : ℝ × ℝ → V)
    (hloc : ∀ s, ∃ U ∈ 𝓝 s, ∃ R : ℝ × ℝ → V, ContDiff ℝ ∞ R ∧
      ∀ s' ∈ U, ∀ t, |t| ≤ 1 → F (s', t) = R (s', t)) :
    ∃ β : ℝ × ℝ → V, ContDiff ℝ ∞ β ∧ ∀ s t, |t| ≤ 1 → β (s, t) = F (s, t) := by
  choose U hU R hR hFR using hloc
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ)
    (isClosed_univ : IsClosed (univ : Set (ℝ × ℝ))) (fun s : ℝ => interior (U s) ×ˢ (univ : Set ℝ))
    (fun s => isOpen_interior.prod isOpen_univ)
    (fun p _ => mem_iUnion.2 ⟨p.1, mem_interior_iff_mem_nhds.2 (hU p.1), mem_univ _⟩)
  refine ⟨fun p => ∑ᶠ i, f i p • R i p, ?_, fun s t ht => ?_⟩
  · rw [← contMDiff_iff_contDiff]
    exact f.contMDiff_finsum_smul fun i x _ => (hR i).contMDiff.contMDiffAt
  · have h := f.finsum_smul_mem_convex (g := R) (t := {F (s, t)}) (mem_univ (s, t))
      (fun i hi => ?_) (convex_singleton _)
    · exact h
    · have hmem : ((s, t) : ℝ × ℝ) ∈ interior (U i) ×ˢ (univ : Set ℝ) :=
        hf i (subset_closure (Function.mem_support.2 hi))
      exact (hFR i s (interior_subset hmem.1) t ht).symm

/-- A smooth map of the plane which has period `1` in the first variable on the closed strip
agrees on the closed strip with a smooth map which has period `1` in the first variable
everywhere. -/
theorem exists_contDiff_periodic_eqOn_strip {β₀ : ℝ × ℝ → V} (h₀ : ContDiff ℝ ∞ β₀)
    (hper : ∀ s t, |t| ≤ 1 → β₀ (s + 1, t) = β₀ (s, t)) :
    ∃ β : ℝ × ℝ → V, ContDiff ℝ ∞ β ∧ (∀ s t, β (s + 1, t) = β (s, t)) ∧
      ∀ s t, |t| ≤ 1 → β (s, t) = β₀ (s, t) := by
  -- a cut-off in the lengthwise variable: `0` for `s ≤ 1/4` and `1` for `3/4 ≤ s`
  set χ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ s, s ≤ 1 / 4 → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ1 : ∀ s, 3 / 4 ≤ s → χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- `G` is `β₀` for `s ≤ 1/4` and the translate of `β₀` for `3/4 ≤ s`
  set G : ℝ × ℝ → V := fun p => β₀ p + χ p.1 • (β₀ (p.1 - 1, p.2) - β₀ p) with hG
  have hGs : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => β₀ (p.1 - 1, p.2) :=
      h₀.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact h₀.add ((hχs.comp contDiff_fst).smul (h1.sub h₀))
  have hG0 : ∀ s t, s ≤ 1 / 4 → G (s, t) = β₀ (s, t) := fun s t hs => by
    simp only [hG, hχ0 s hs, zero_smul, add_zero]
  have hG1 : ∀ s t, 3 / 4 ≤ s → G (s, t) = β₀ (s - 1, t) := fun s t hs => by
    simp only [hG, hχ1 s hs, one_smul, add_sub_cancel]
  have hGstrip : ∀ s t, |t| ≤ 1 → G (s, t) = β₀ (s, t) := fun s t ht => by
    have h1 := hper (s - 1) t ht
    rw [sub_add_cancel] at h1
    simp only [hG, ← h1, sub_self, smul_zero, add_zero]
  have hGper : ∀ s t, |s| ≤ 1 / 4 → G (s + 1, t) = G (s, t) := fun s t hs => by
    rw [hG1 (s + 1) t (by linarith [(abs_le.1 hs).1]), hG0 s t (abs_le.1 hs).2,
      add_sub_cancel_right]
  have hfl : ∀ (s : ℝ) (m : ℤ), (m : ℝ) ≤ s → s < m + 1 → ⌊s⌋ = m := fun s m h1 h2 =>
    Int.floor_eq_iff.2 ⟨h1, h2⟩
  -- on every translate of the enlarged period the map `G ∘ (s - ⌊s⌋)` is a translate of `G`
  have key : ∀ (k : ℤ) (s t : ℝ), -(1 / 4) ≤ s - k → s - k ≤ 1 + 1 / 4 →
      G (s - ⌊s⌋, t) = G (s - k, t) := by
    intro k s t h1 h2
    rcases lt_or_ge (s - k) 0 with hc1 | hc1
    · rw [hfl s (k - 1) (by push_cast; linarith) (by push_cast; linarith),
        ← hGper (s - k) t (abs_le.2 ⟨h1, by linarith⟩)]
      push_cast
      congr 2
      ring
    · rcases lt_or_ge (s - k) 1 with hc2 | hc2
      · rw [hfl s k (by linarith) (by linarith)]
      · rw [hfl s (k + 1) (by push_cast; linarith) (by push_cast; linarith)]
        have h3 := hGper (s - k - 1) t (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [sub_add_cancel] at h3
        rw [h3]
        push_cast
        congr 2
        ring
  refine ⟨fun p => G (p.1 - ⌊p.1⌋, p.2), ?_, fun s t => ?_, fun s t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨s₀, t₀⟩
    have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => G (p.1 - ⌊s₀⌋, p.2)) (s₀, t₀) :=
      (hGs.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt
    refine hsm.congr_of_eventuallyEq ?_
    have hball : Ioo (s₀ - 1 / 4) (s₀ + 1 / 4) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s₀, t₀) : ℝ × ℝ) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) Filter.univ_mem
    filter_upwards [hball] with p hp
    have h1 := Int.floor_le s₀
    have h2 := Int.lt_floor_add_one s₀
    exact key ⌊s₀⌋ p.1 p.2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
  · show G (s + 1 - ⌊s + 1⌋, t) = G (s - ⌊s⌋, t)
    rw [Int.floor_add_one]
    push_cast
    congr 2
    ring
  · show G (s - ⌊s⌋, t) = β₀ (s, t)
    rw [hGstrip _ _ ht]
    have hp : Function.Periodic (fun x : ℝ => β₀ (x, t)) 1 := fun x => hper x t ht
    have := hp.sub_int_mul_eq (x := s) ⌊s⌋
    simpa using this

/-- **Bands from local pieces.**  Maps `F i` of the closed strip `ℝ × [-1, 1]` which have period
`1`, are given near every cross-section by a smooth map of the plane with injective derivative on
the cross-section, and are jointly injective modulo the period, extend to a family of bands.
Outside the closed strip the local pieces need not agree. -/
theorem exists_isBandFamily_of_local {n : ℕ} (F : Fin n → ℝ × ℝ → V)
    (hper : ∀ i s t, |t| ≤ 1 → F i (s + 1, t) = F i (s, t))
    (hloc : ∀ i s, ∃ U ∈ 𝓝 s, ∃ R : ℝ × ℝ → V, ContDiff ℝ ∞ R ∧
      (∀ s' ∈ U, ∀ t, |t| ≤ 1 → F i (s', t) = R (s', t)) ∧
      ∀ t, |t| ≤ 1 → Function.Injective (fderiv ℝ R (s, t)))
    (hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → F i (s, t) = F j (s', t') →
      i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) :
    ∃ b : Fin n → ℝ × ℝ → V, IsBandFamily 𝓘(ℝ, V) b ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) = F i (s, t) := by
  have hex : ∀ i, ∃ β : ℝ × ℝ → V, ContDiff ℝ ∞ β ∧ (∀ s t, β (s + 1, t) = β (s, t)) ∧
      ∀ s t, |t| ≤ 1 → β (s, t) = F i (s, t) := by
    intro i
    obtain ⟨β₀, h₀, h₀F⟩ := exists_contDiff_eqOn_strip (F i) fun s => by
      obtain ⟨U, hU, R, hR, hFR, -⟩ := hloc i s
      exact ⟨U, hU, R, hR, hFR⟩
    obtain ⟨β, hβ, hβper, hββ₀⟩ := exists_contDiff_periodic_eqOn_strip h₀ fun s t ht => by
      rw [h₀F _ _ ht, h₀F _ _ ht, hper i s t ht]
    exact ⟨β, hβ, hβper, fun s t ht => (hββ₀ s t ht).trans (h₀F s t ht)⟩
  choose b hb hbper hbF using hex
  refine ⟨b, isBandFamily_iff_fderiv.2 ⟨hb, hbper, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩, hbF⟩
  · obtain ⟨U, hU, R, hR, hFR, hRinj⟩ := hloc i s
    have hd : ∀ {g : ℝ × ℝ → V}, ContDiff ℝ ∞ g → DifferentiableAt ℝ g (s, t) := fun hg =>
      (hg.differentiable (by simp)).differentiableAt
    rw [fderiv_eq_of_eqOn_strip hU ht (hd (hb i)) (hd hR)
      fun s' hs' t' ht' => (hbF i s' t' ht').trans (hFR s' hs' t' ht')]
    exact hRinj t ht
  · rw [hbF i s t ht, hbF j s' t' ht'] at h
    exact hinj i j s t s' t' ht ht' h

end Skein
