/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic

/-!
# Thin bands of a family of germs of tangles form an isotopy

The thin bands `Skein.thinBand w` of a smooth family of germs of tangles with ends depend
smoothly on the time and on the point of the band together, also when the width depends smoothly
on the time.  As soon as they are tangle params at all times, the stated tangles of the two ends
of the family are isotopic.

## Main statements

* `Skein.KRel.isotopicB_of_thinBand_family`: the general form, for a width depending on the time.
* `Skein.KRel.IsTangleGermFamily.isotopicB_thinBand`: a family of germs of tangles is an isotopy
  of its thin bands of one width.
* `Skein.KRel.IsTangleGerm.isotopicB_thinBand`: the thin bands of two widths of one germ are
  isotopic.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {n m : ℕ}

/-- The change of parameters `(u, s, t) ↦ (u, s, wd u * t)` of the thin bands of a family, for a
width `wd` depending smoothly on the time, is smooth. -/
theorem contDiff_thinParam {wd : ℝ → ℝ} (hwd : ContDiff ℝ ∞ wd) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, widthAffine 0 (wd p.1) p.2) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    (contDiff_const.add ((hwd.comp contDiff_fst).mul contDiff_snd.snd)))

/-- The thin bands of a smooth family of maps of the plane, of a width depending smoothly on the
time, depend smoothly on the time and the point together. -/
theorem contMDiff_thinBand_family {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {C : ℝ → Fin n → ℝ × ℝ → M} {i : Fin n}
    (hC : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2) {wd : ℝ → ℝ}
    (hwd : ContDiff ℝ ∞ wd) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ => thinBand (wd p.1) (C p.1) i p.2 :=
  hC.comp (contDiff_thinParam hwd).contMDiff

/-- The thin bands of a family of maps which is smooth on the strip over `[0, 1]`, of a width
depending smoothly on the time, depend smoothly on the time and the point together on the
product of the line of times with the rectangle `[0, 1] × [-1, 1]`. -/
theorem contMDiffOn_thinBand_family {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {J : ModelWithCorners ℝ E H} {A : ℝ → Fin m → ℝ × ℝ → M} {j : Fin m}
    (hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) {wd : ℝ → ℝ} (hwd : ContDiff ℝ ∞ wd) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun p : ℝ × ℝ × ℝ => thinBand (wd p.1) (A p.1) j p.2)
      (univ ×ˢ bandRect) :=
  hA.comp (contDiff_thinParam hwd).contMDiff.contMDiffOn
    fun _ hp => ⟨mem_univ _, hp.2.1, mem_univ _⟩

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- A jointly smooth family of maps whose thin bands, of a width depending smoothly on the time,
are tangle params at all times of `[0, 1]` is an isotopy between the stated tangles swept out
by the thin bands of its two ends, with the same states. -/
theorem isotopicB_of_thinBand_family {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => C q.1 i q.2)
    (hA : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 j q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    {wd : ℝ → ℝ} (hwd : ContDiff ℝ ∞ wd)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleParam I X (thinBand (wd u) (C u)) (thinBand (wd u) (A u)))
    (σ : Fin m → Bool → L) {T T' : StatedTangle I X L}
    (h0 : T.1 = (bandSystemSet (thinBand (wd 0) (C 0)) (thinBand (wd 0) (A 0)),
      bandEnds (thinBand (wd 0) (A 0)) σ))
    (h1 : T'.1 = (bandSystemSet (thinBand (wd 1) (C 1)) (thinBand (wd 1) (A 1)),
      bandEnds (thinBand (wd 1) (A 1)) σ)) :
    T.IsotopicB T' :=
  ⟨n, m, fun u => thinBand (wd u) (C u), fun u => thinBand (wd u) (A u), σ,
    ⟨fun i => contMDiff_thinBand_family (hC i) hwd,
      fun j => contMDiffOn_thinBand_family (hA j) hwd⟩, hT, h0, h1⟩

/-- **A family of germs of tangles is an isotopy of its thin bands.**  If the thin bands of
width `w` of a smooth family of germs of tangles are tangle params at all times of `[0, 1]`,
the stated tangles they sweep out at the times `0` and `1`, with the same states, are
isotopic. -/
theorem IsTangleGermFamily.isotopicB_thinBand {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I X C A) {w : ℝ}
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (thinBand w (C u)) (thinBand w (A u)))
    (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam (hT 0 (left_mem_Icc.2 zero_le_one)) σ).IsotopicB
      (StatedTangle.ofParam (hT 1 (right_mem_Icc.2 zero_le_one)) σ) :=
  isotopicB_of_thinBand_family (wd := fun _ => w) h.contMDiff h.contMDiffOn contDiff_const hT σ
    rfl rfl

/-- **The thin bands of one germ of a tangle are isotopic to each other.**  If the thin bands
of a germ of a tangle are tangle params for all widths up to the larger of `w₀` and `w₁`, the
stated tangles swept out by the bands of the widths `w₀` and `w₁`, with the same states, are
isotopic: the width runs through `(1 - u) * w₀ + u * w₁`. -/
theorem IsTangleGerm.isotopicB_thinBand {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGerm I X c a) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀)
    (hw₁ : 0 < w₁)
    (hT : ∀ w : ℝ, 0 < w → w ≤ max w₀ w₁ → IsTangleParam I X (thinBand w c) (thinBand w a))
    (σ : Fin m → Bool → L) :
    (StatedTangle.ofParam (hT w₀ hw₀ (le_max_left _ _)) σ).IsotopicB
      (StatedTangle.ofParam (hT w₁ hw₁ (le_max_right _ _)) σ) := by
  have hwd : ContDiff ℝ ∞ fun u : ℝ => (1 - u) * w₀ + u * w₁ := by fun_prop
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) * w₀ + u * w₁ := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using hw₀
    · have h0 := mul_nonneg (sub_nonneg.2 hu.2) hw₀.le
      have h1 := mul_pos hu0 hw₁
      linarith
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * w₀ + u * w₁ ≤ max w₀ w₁ := by
    intro u hu
    have h0 := mul_le_mul_of_nonneg_left (le_max_left w₀ w₁) (sub_nonneg.2 hu.2)
    have h1 := mul_le_mul_of_nonneg_left (le_max_right w₀ w₁) hu.1
    linarith
  refine isotopicB_of_thinBand_family (C := fun _ => c) (A := fun _ => a)
    (wd := fun u => (1 - u) * w₀ + u * w₁)
    (fun i => (h.closed.1 i).comp contDiff_snd.contMDiff)
    (fun j => (h.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2) hwd
    (fun u hu => hT _ (hpos u hu) (hle u hu)) σ ?_ ?_
  · simp
  · simp

end Skein.KRel
