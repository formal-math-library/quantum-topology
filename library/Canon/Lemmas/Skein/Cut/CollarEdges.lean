/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarChart

/-!
# The long edges of a rectangle go to the edges of a band chart

Let `b` be a band chart of a subset `B` of a thickened surface and `f` a smooth rectangle which
is `b ∘ θ` for a smooth map `θ` of the rectangle into the strip `ℝ × [-1, 1]`.  At a point `p`
of a long edge of the rectangle where `f` is immersed and open into `B`, the map `θ` takes its
value on an edge of the strip: otherwise a local left inverse of `f` after `b` would be a smooth
map of a neighbourhood of `θ p` in the plane into the rectangle with invertible differential and
the boundary point `p` in its image.

## Main results

* `Skein.IsBandChart.exists_mem_nhds_injOn`: a band chart is injective near every point of the
  strip.
* `Skein.IsBandChart.abs_snd_eq_one_of_open`: the long edges go to the edges.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A band chart is injective near every point of the strip. -/
theorem IsBandChart.exists_mem_nhds_injOn {B : Set (S × ℝ)} {b : ℝ × ℝ → S × ℝ}
    (hb : IsBandChart B b) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :
    ∃ V ∈ 𝓝 q₀, InjOn b (V ∩ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := by
  -- the chart after a translation which moves the point to the middle of the rectangle
  set c : ℝ × ℝ := (q₀.1 - 1 / 2, 0) with hc
  set g : ℝ × ℝ → ℝ × ℝ := fun x => x + c with hg
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hgm : MapsTo g bandRect ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) := fun x hx =>
    ⟨mem_univ _, by simpa [hg, hc] using hx.2⟩
  have hx₀ : ((1 / 2 : ℝ), q₀.2) ∈ bandRect := ⟨⟨by norm_num, by norm_num⟩, hq₀.2⟩
  have hginj : ∀ x, Injective (fderiv ℝ g x) := fun x => by
    have h1 : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
      (hasFDerivAt_id x).add_const c
    rw [h1.fderiv]
    exact fun v w hvw => hvw
  obtain ⟨h, -, hh⟩ := exists_contMDiffAt_leftInverse (hb.contMDiffOn_comp hgs hgm) hx₀
    (hb.injective_mfderivWithin_comp hgs hgm uniqueDiffOn_bandRect hx₀ (hginj _))
  obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hh
  have key : ∀ q ∈ (fun q : ℝ × ℝ => q - c) ⁻¹' (U ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∩
      (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, h (b q) = q - c := by
    intro q hq
    have hmem : q - c ∈ U ∩ bandRect :=
      ⟨hq.1.1, Ioo_subset_Icc_self hq.1.2.1, by simpa [hc] using hq.2.2⟩
    have h1 : h ((b ∘ g) (q - c)) = q - c := hUsub hmem
    simpa [hg] using h1
  refine ⟨(fun q : ℝ × ℝ => q - c) ⁻¹' (U ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ?_, ?_⟩
  · have hcont : Continuous fun q : ℝ × ℝ => q - c := by fun_prop
    refine hcont.continuousAt.preimage_mem_nhds ?_
    have e : q₀ - c = ((1 / 2 : ℝ), q₀.2) := by
      ext <;> simp [hc]
    rw [e]
    exact Filter.inter_mem hU ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩)
  · intro q hq q' hq' hqq'
    have h1 : q - c = q' - c := by rw [← key q hq, ← key q' hq', hqq']
    exact sub_left_injective h1

/-- **The long edges go to the edges.**  Let `b` be a band chart of `B`, and let the rectangle
`f`, smooth on `[0, 1] × [-1, 1]`, be `b ∘ θ` for a smooth map `θ` of the rectangle into the
strip `ℝ × [-1, 1]`.  Let `p` be a point of a long edge `s = ± 1` of the rectangle at which the
differential of `f` along the rectangle is injective and `f` is open into `B`.  Then `θ p` lies
on an edge of the strip. -/
theorem IsBandChart.abs_snd_eq_one_of_open {B : Set (S × ℝ)} {b f : ℝ × ℝ → S × ℝ}
    {θ : ℝ × ℝ → ℝ × ℝ} (hb : IsBandChart B b)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f bandRect)
    (hθs : ContDiffOn ℝ ∞ θ bandRect) (hθle : ∀ p ∈ bandRect, |(θ p).2| ≤ 1)
    (hθ : ∀ p ∈ bandRect, b (θ p) = f p) {p : ℝ × ℝ} (hp : p ∈ bandRect)
    (hd : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f bandRect p))
    (hopen : ∀ U ∈ 𝓝 p, ∃ O ∈ 𝓝 (f p), O ∩ B ⊆ f '' (U ∩ bandRect))
    (hp2 : |p.2| = 1) : |(θ p).2| = 1 := by
  by_contra hne
  have hlt : |(θ p).2| < 1 := lt_of_le_of_ne (hθle p hp) hne
  have hstrip : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 (θ p) :=
    Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, abs_lt.1 hlt⟩)
      (prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hθp : θ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hstrip
  -- the chart is injective near `θ p`, and `f` has a left inverse near `p`
  obtain ⟨V, hV, hVinj⟩ := hb.exists_mem_nhds_injOn hθp
  obtain ⟨h, hh, hhf⟩ := exists_contMDiffAt_leftInverse hf hp hd
  have hhp : h (f p) = p := hhf.self_of_nhdsWithin hp
  -- the left inverse after the chart, a smooth map of the plane near `θ p`
  have hbat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b (θ p) :=
    hb.contMDiffOn.contMDiffAt hstrip
  have hρ : ContDiffAt ℝ ∞ (fun q => h (b q)) (θ p) := by
    rw [← contMDiffAt_iff_contDiffAt]
    rw [← hθ p hp] at hh
    exact hh.comp (θ p) hbat
  have hρp : h (b (θ p)) = p := by rw [hθ p hp, hhp]
  -- near `θ p` it has its values in the rectangle and is a right inverse of `θ`
  have hA : ∀ᶠ q in 𝓝 (θ p), h (b q) ∈ bandRect ∧ θ (h (b q)) = q := by
    have hθc : ContinuousWithinAt θ bandRect p := hθs.continuousOn p hp
    obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hhf.and (hθc hV))
    obtain ⟨O, hO, hOB⟩ := hopen U hU
    rw [← hθ p hp] at hO
    filter_upwards [hbat.continuousAt.preimage_mem_nhds hO, hV, hstrip] with q hqO hqV hqs
    obtain ⟨p', hp', hfp'⟩ := hOB ⟨hqO, hb.image_subset ⟨q, hqs, rfl⟩⟩
    obtain ⟨h1, h2⟩ := hUsub hp'
    have h3 : h (b q) = p' := by rw [← hfp', h1]
    rw [h3]
    refine ⟨hp'.2, hVinj ⟨h2, mem_univ _, abs_le.1 (hθle p' hp'.2)⟩ ⟨hqV, hqs⟩ ?_⟩
    rw [hθ p' hp'.2, hfp']
  -- so its differential at `θ p` is invertible
  have hρs : HasStrictFDerivAt (fun q => h (b q)) (fderiv ℝ (fun q => h (b q)) (θ p)) (θ p) :=
    hρ.hasStrictFDerivAt (by simp)
  have hθd : HasFDerivWithinAt θ (fderivWithin ℝ θ bandRect p) bandRect (h (b (θ p))) := by
    rw [hρp]
    exact ((hθs p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hcomp : HasFDerivAt (θ ∘ fun q => h (b q))
      ((fderivWithin ℝ θ bandRect p).comp (fderiv ℝ (fun q => h (b q)) (θ p))) (θ p) :=
    hθd.comp_hasFDerivAt (θ p) hρs.hasFDerivAt (hA.mono fun q hq => hq.1)
  have hid : HasFDerivAt (θ ∘ fun q => h (b q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (θ p) :=
    (hasFDerivAt_id (θ p)).congr_of_eventuallyEq (hA.mono fun q hq => hq.2)
  have heq := hcomp.unique hid
  have hinj : Injective (fderiv ℝ (fun q => h (b q)) (θ p)) := fun v w hvw => by
    have h1 := DFunLike.congr_fun heq v
    have h2 := DFunLike.congr_fun heq w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hvw]
  have hsurj : LinearMap.range
      (fderiv ℝ (fun q => h (b q)) (θ p) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)
  -- hence the rectangle is a neighbourhood of `p`
  have hnhds : bandRect ∈ 𝓝 (p.1, p.2) := by
    have h1 := hρs.map_nhds_eq_of_surj hsurj
    rw [hρp] at h1
    rw [← h1]
    exact hA.mono fun q hq => hq.1
  have h2 : p.2 ∈ Ioo (-1 : ℝ) 1 := by
    rw [← interior_Icc, mem_interior_iff_mem_nhds]
    exact (prod_mem_nhds_iff.1 hnhds).2
  exact absurd hp2 (abs_lt.2 h2).ne

end Skein
