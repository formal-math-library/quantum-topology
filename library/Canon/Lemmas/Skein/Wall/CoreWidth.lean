/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.BoundaryTangle
import Canon.Lemmas.Skein.Wall.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cut-off functions on the thickened surface and width functions of bands

The bands of a boundary tangle are made thin near chosen places by width functions of the
parameter along the band.  Here the width is read off a function `r` on the thickened surface
at the core point: `s ↦ r (core point at s)`.

## Main results

* `Skein.KRel.exists_contMDiff_cutoff`: a smooth function on the thickened surface with values
  in `[0, 1]` which vanishes near a closed set and is `1` near a compact set disjoint from it.
* `Skein.IsTangleParam.exists_width`: for a smooth `r` with values in `(0, 1]` which is `1` near
  the boundary, the functions `s ↦ r (core point at s)`, extended by `1` outside `[0, 1]` for
  the arcs, are smooth width functions, periodic for the closed bands and `1` at the ends of
  the arcs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

namespace KRel

/-- A smooth function on the thickened surface with values in `[0, 1]` which vanishes near a
closed set and is `1` near a compact set disjoint from it. -/
theorem exists_contMDiff_cutoff [T2Space S] [SecondCountableTopology S] {A F : Set (S × ℝ)}
    (hA : IsClosed A) (hF : IsCompact F) (hAF : Disjoint A F) :
    ∃ f : S × ℝ → ℝ, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y, f y ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ y in 𝓝ˢ A, f y = 0) ∧ ∀ᶠ y in 𝓝ˢ F, f y = 1 := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I.prod 𝓘(ℝ, ℝ)) hA
    hF.isClosed hAF (n := ⊤)
  exact ⟨f, f.contMDiff, h01, h0, h1⟩

end KRel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **Width functions from a function of the core point.**  For a smooth function `r` on the
thickened surface with values in `(0, 1]`, equal to `1` near the boundary, the functions
`s ↦ r (core point at s)` are width functions of the bands of a boundary tangle: smooth on the
line (for an arc: extended by `1` outside `[0, 1]`, smooth because `r = 1` near the two ends),
periodic for the closed bands, with values in `(0, 1]`, equal to `1` at the ends of the arcs. -/
theorem IsTangleParam.exists_width {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I X c a) {r : S × ℝ → ℝ}
    (hr : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ r) (hr01 : ∀ y, r y ∈ Ioc (0 : ℝ) 1)
    (hbd : ∀ᶠ y in 𝓝ˢ ((I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)), r y = 1) :
    ∃ (ρc : Fin n → ℝ → ℝ) (ρa : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ρc i)) ∧
      (∀ i t, ρc i (t + 1) = ρc i t) ∧ (∀ i t, ρc i t ∈ Ioc (0 : ℝ) 1) ∧
      (∀ j, ContDiff ℝ ∞ (ρa j)) ∧ (∀ j t, ρa j t ∈ Ioc (0 : ℝ) 1) ∧ (∀ j, ρa j 0 = 1) ∧
      (∀ j, ρa j 1 = 1) ∧ (∀ i s, ρc i s = r (c i (s, 0))) ∧
      ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ρa j s = r (a j (s, 0)) := by
  classical
  obtain ⟨⟨⟨hcsmooth, hcper, -, -, -⟩, hasmooth, -, -, habd, -⟩, -, -, -⟩ := hp
  have hline : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have h0rect : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((s, 0) : ℝ × ℝ) ∈ bandRect := fun hs =>
    ⟨hs, by norm_num, by norm_num⟩
  -- `r` is `1` at the ends of the arcs, and near them
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 t,
      (if s ∈ Icc (0 : ℝ) 1 then r (a j (s, 0)) else 1) = 1 := by
    intro j t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have hmem : a j (t, 0) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (habd j (t, 0) (h0rect htI)).2 ht
    have hnhds : ∀ᶠ y in 𝓝 (a j (t, 0)), r y = 1 := hbd.filter_mono (nhds_le_nhdsSet hmem)
    have hcontOn : ContinuousOn (fun s : ℝ => a j (s, 0)) (Icc 0 1) :=
      (hasmooth j).continuousOn.comp hline.continuous.continuousOn fun s hs => h0rect hs
    have hcont : ContinuousWithinAt (fun s : ℝ => a j (s, 0)) (Icc 0 1) t := hcontOn t htI
    have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, r (a j (s, 0)) = 1 := hcont.eventually hnhds
    filter_upwards [eventually_nhdsWithin_iff.1 hev] with s hs
    split_ifs with hsI
    · exact hs hsI
    · rfl
  refine ⟨fun i s => r (c i (s, 0)), fun j s => if s ∈ Icc (0 : ℝ) 1 then r (a j (s, 0)) else 1,
    fun i => ?_, fun i t => ?_, fun i t => hr01 _, fun j => ?_, fun j t => ?_, fun j => ?_,
    fun j => ?_, fun i s => rfl, fun j s hs => if_pos hs⟩
  · exact contMDiff_iff_contDiff.1
      (hr.comp ((hcsmooth i).comp (contMDiff_iff_contDiff.2 hline)))
  · show r (c i (t + 1, 0)) = r (c i (t, 0))
    rw [hcper i t 0]
  · refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs0 : s = 0
    · subst hs0
      exact contDiffAt_const.congr_of_eventuallyEq (hend j 0 (Or.inl rfl))
    by_cases hs1 : s = 1
    · subst hs1
      exact contDiffAt_const.congr_of_eventuallyEq (hend j 1 (Or.inr rfl))
    by_cases hsI : s ∈ Icc (0 : ℝ) 1
    · have hsoo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne hsI.2 hs1⟩
      have hrect : bandRect ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds hsoo.1 hsoo.2) (Icc_mem_nhds (by norm_num) (by norm_num))
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (a j) (s, 0) :=
        ((hasmooth j) (s, 0) (h0rect hsI)).contMDiffAt hrect
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s' : ℝ => r (a j (s', 0))) s :=
        hr.contMDiffAt.comp s (h1.comp s (contMDiff_iff_contDiff.2 hline).contMDiffAt)
      refine (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hsoo.1 hsoo.2] with s' hs'
      exact if_pos hs'
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hsI] with s' hs'
      exact if_neg hs'
  · show (if t ∈ Icc (0 : ℝ) 1 then r (a j (t, 0)) else 1) ∈ Ioc (0 : ℝ) 1
    split_ifs
    · exact hr01 _
    · exact ⟨one_pos, le_rfl⟩
  · exact (hend j 0 (Or.inl rfl)).self_of_nhds
  · exact (hend j 1 (Or.inr rfl)).self_of_nhds

end Skein
