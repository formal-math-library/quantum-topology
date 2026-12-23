/-
Moving the strips in which a framed link crosses a chart.
-/
import Canon.Lemmas.Skein.ChartFamily
import Canon.Lemmas.Skein.StripMove

/-!
# Moving the strips of a framed link in a chart

Let `c` be a chart of a manifold `M` on an open set `Z` of `ℝ³` containing a solid cylinder
about the first axis, and let the bands of a framed link of `M` meet the image of the chart in
the image of finitely many strips over the heights of the cylinder, together with a set `Y`
away from the tubes about the strips.  The map `Skein.StripTube.stripMap`, read in the chart
(`Skein.chartMap`), then carries the bands to the bands of a framed link which meets the chart
in the moved strips and in `Y`, and a smooth family of data moves the framed link by an isotopy
of bands.  The points of the bands keep their parameters: a window of a band which is the image
of a strip, in the parameter across the strip, becomes the image of the moved strip in the same
parameter.

## Main results

* `Skein.StripTube.IsStripMove.chartMap_strip`: the chart map on the image of a point of a
  strip.
* `Skein.StripTube.IsStripMove.isBandFamily_chartMap`: the moved bands.
* `Skein.StripTube.bandIsotopic_of_isStripMove`: a smooth family of strip data moves a framed
  link by an isotopy of bands.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z Y : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ} {J : Set ℝ} {R w₁ w₂ : ℝ}
  {q₀ d₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ}

namespace IsStripMove

/-- The strips over `J` lie in the cylinder. -/
theorem iUnion_strip_inter_slab_subset (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) :
    (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab J ⊆ cyl J R := by
  rintro p ⟨hp, hJ⟩
  obtain ⟨i, t, ht, htp⟩ := mem_iUnion.1 hp
  refine ⟨hJ, ?_⟩
  have h1 : ‖(t : ℂ) * d₀ i (p 0)‖ ≤ w₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.width i _ hJ).le
  have h2 := norm_add_le (q₀ i (p 0)) ((t : ℂ) * d₀ i (p 0))
  rw [htp]
  linarith [h.inside₀ i _ hJ, h.lt]

/-- The chart map of `stripMap` on the image of a point of the `i`-th strip: the image of the
point of the moved strip with the same parameter across the strip. -/
theorem chartMap_strip (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) (hc : IsChartOn IM c c' Z)
    (hZ : cyl J R ⊆ Z) (i : Fin m) {y : ℝ} (hy : y ∈ J) {t : ℝ} (ht : |t| ≤ 1) :
    chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (c (pt y (q₀ i y + t * d₀ i y))) =
      c (pt y (q i y + t * (exp (φ i y * I) * d₀ i y))) := by
  have hmem : pt y (q₀ i y + t * d₀ i y) ∈ Z :=
    hZ (h.iUnion_strip_inter_slab_subset ⟨mem_iUnion.2 ⟨i, t, ht, rfl⟩, hy⟩)
  rw [hc.chartMap_apply _ hmem, h.stripMap_strip i hy ht]

/-- **The moved bands.**  Let a family of bands of `M` meet the image of the chart in the image
of the strips over the closed interval `[y₀, y₁]` of heights and of a set `Y` away from the
tubes about the strips and disjoint from the moved strips.  Then the bands composed with the
chart map of `stripMap` form a family of bands; it sweeps out the part of the given bands
outside the chart and the image of the moved strips and of `Y`. -/
theorem isBandFamily_chartMap [T2Space M] {y₀ y₁ : ℝ}
    (h : IsStripMove (Icc y₀ y₁) R w₁ w₂ q₀ d₀ q φ) (hc : IsChartOn IM c c' Z)
    (hZ : cyl (Icc y₀ y₁) R ⊆ Z) (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i))
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily IM b)
    (hX : bandSet b ∩ c '' Z =
      c '' (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁))) (hYZ : Y ⊆ Z)
    (hY : ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ → ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    (hYq : ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ → ∀ i, p ∉ moved d₀ q φ i) :
    IsBandFamily IM (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) ∧
      bandSet (fun i p => chartMap c c' Z (stripMap w₁ w₂ q₀ q φ) (b i p)) =
        (bandSet b \ c '' Z) ∪
          c '' (Y ∪ (⋃ i, moved d₀ q φ i) ∩ slab (Icc y₀ y₁)) := by
  have hXZ : Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁) ⊆ Z :=
    union_subset hYZ (h.iUnion_strip_inter_slab_subset.trans hZ)
  have key := hc.isBandFamily_chartMap (isCompact_cyl y₀ y₁ R) hZ
    (contDiff_stripMap_single w₁ w₂ hq₀ hq hφ) (h.mapsTo_stripMap hZ)
    (fun p hp => h.stripMap_of_notMem_cyl hp) hb hX hXZ (h.injOn_stripMap hY hYq)
    fun p hp => h.injective_fderiv_stripMap isClosed_Icc hq₀ hq hφ hY hp
  rw [h.stripMap_image hY] at key
  exact key

end IsStripMove

/-- **A framed link moved by a family of strip data.**  Let the framed link `L` meet the image
of the chart in the image of the strips over the closed interval `[y₀, y₁]` of heights and of
a set `Y` away from the tubes about the strips.  Let centre lines `q u i` and angles `φ u i`
depend smoothly on the parameter `u`, jointly with the height, and satisfy for every `u` in
`[0, 1]` the conditions of a strip move, the moved strips being disjoint from `Y`.  Then framed
links which are `L` outside the chart and meet it in the moved strips at the times `0` and `1`,
and in `Y`, are joined by an isotopy of bands. -/
theorem bandIsotopic_of_isStripMove [T2Space M] {y₀ y₁ : ℝ} (hc : IsChartOn IM c c' Z)
    (hZ : cyl (Icc y₀ y₁) R ⊆ Z) (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i)) {q : ℝ → Fin m → ℝ → ℂ}
    {φ : ℝ → Fin m → ℝ → ℝ} (hq : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 i p.2)
    (hφ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 i p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsStripMove (Icc y₀ y₁) R w₁ w₂ q₀ d₀ (q u) (φ u))
    {L L₀ L₁ : FramedLink IM M}
    (hX : (L : Set M) ∩ c '' Z =
      c '' (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁))) (hYZ : Y ⊆ Z)
    (hY : ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ → ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    (hYq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Y, p 0 ∈ Icc y₀ y₁ →
      ∀ i, p ∉ IsStripMove.moved d₀ (q u) (φ u) i)
    (h0 : (L₀ : Set M) = ((L : Set M) \ c '' Z) ∪
      c '' (Y ∪ (⋃ i, IsStripMove.moved d₀ (q 0) (φ 0) i) ∩ slab (Icc y₀ y₁)))
    (h1 : (L₁ : Set M) = ((L : Set M) \ c '' Z) ∪
      c '' (Y ∪ (⋃ i, IsStripMove.moved d₀ (q 1) (φ 1) i) ∩ slab (Icc y₀ y₁))) :
    L₀.BandIsotopic L₁ := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((Real.smoothTransition p.1, p.2) : ℝ × ℝ) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hu : ∀ u, IsStripMove (Icc y₀ y₁) R w₁ w₂ q₀ d₀ (q (Real.smoothTransition u))
      (φ (Real.smoothTransition u)) := fun u => h _ (hσ u)
  have hqu : ∀ u i, ContDiff ℝ ∞ (q u i) := fun u i =>
    (hq i).comp (contDiff_const.prodMk contDiff_id)
  have hφu : ∀ u i, ContDiff ℝ ∞ (φ u i) := fun u i =>
    (hφ i).comp (contDiff_const.prodMk contDiff_id)
  have hXZ : Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab (Icc y₀ y₁) ⊆ Z :=
    union_subset hYZ ((hu 0).iUnion_strip_inter_slab_subset.trans hZ)
  refine hc.bandIsotopic_chartMap (isCompact_cyl y₀ y₁ R) hZ
    (Φ := fun u => stripMap w₁ w₂ q₀ (q (Real.smoothTransition u))
      (φ (Real.smoothTransition u)))
    (contDiff_stripMap w₁ w₂ hq₀ (q := fun u => q (Real.smoothTransition u))
      (φ := fun u => φ (Real.smoothTransition u)) (fun i => (hq i).comp hσs)
      fun i => (hφ i).comp hσs)
    (fun u => (hu u).mapsTo_stripMap hZ) (fun u p hp => (hu u).stripMap_of_notMem_cyl hp) hX hXZ
    (fun u _ => (hu u).injOn_stripMap hY (hYq _ (hσ u)))
    (fun u _ p hp => (hu u).injective_fderiv_stripMap isClosed_Icc hq₀ (hqu _) (hφu _) hY hp)
    ?_ ?_
  · rw [h0, Real.smoothTransition.zero, (h 0 ⟨le_rfl, zero_le_one⟩).stripMap_image hY]
  · rw [h1, Real.smoothTransition.one, (h 1 ⟨zero_le_one, le_rfl⟩).stripMap_image hY]

end Skein.StripTube
