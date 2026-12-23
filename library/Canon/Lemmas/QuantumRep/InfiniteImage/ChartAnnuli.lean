/-
Annuli given in a chart of angle and radius, on the upper sheet of the standard surface.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.StarAnnuli
import Canon.Lemmas.Skein.ChartAnnuli

/-!
# Annuli in a chart, on the upper sheet

Annuli of the plane which cross once every curve of constant angle of a chart of angle and
radius (`Skein.PlanarAnnuli.IsChartRegion`), and lie in regions of the chart over which the
standard surface of genus `g` has two sheets, lift to the upper sheet.  The lifted annuli form
a framed link of every open subset `U` of `ℝ³` that contains the lifts of the regions, and two
such families of annuli in the same regions give isotopic links of `U`; the chart may move
during the isotopy.

## Main statements

* `Surface.StandardModel.exists_framedLink_opens_sheet_chart`: the framed link of `U` on the
  lifted bands of a chart.
* `Surface.StandardModel.bandIsotopic_sheet_chart`: two families of bands in the same regions
  of a chart, at the times `0` and `1` of the chart, lift to links of `U` joined by an isotopy
  of bands.
* `Surface.StandardModel.bandIsotopic_sheet_chartAnnulus`: the same for the annuli between
  curves of given radii.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g n : ℕ} {Φ : Fin n → ℝ × ℝ × ℝ → ℂ} {a b r₁ r₂ R₁ R₂ : Fin n → ℝ → ℝ}
  {F F₀ F₁ : Fin n → ℝ × ℝ → ℝ}

/-- **Lifted bands of a chart as a framed link.**  Let the regions `a i s < R < b i s` of
charts of angle and radius lie, at a time `u` between `0` and `1`, in the region of the sheets,
with their lifts in the open subset `U` of `ℝ³`.  Then the lift to the upper sheet of the
annuli swept out by bands with radii `F i` in these regions is the image of a framed link of
`U`. -/
theorem exists_framedLink_opens_sheet_chart (h : IsChartRegion Φ a b)
    (hF : IsBandRadius a b F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hΩ : ∀ i s R, a i s < R → R < b i s → Φ i (u, s, R) ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i s R, a i s < R → R < b i s → sheet g 1 (Φ i (u, s, R)) ∈ U) :
    ∃ N : FramedLink (𝓡 3) U, Subtype.val '' (N : Set U) =
      sheet g 1 '' ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (u, p)) (fun s => F i (s, -1))
        fun s => F i (s, 1) := by
  obtain ⟨N, hN⟩ := exists_framedLink_opens_sheet (g := g) (h.isBandFamily_chartBand hF hu)
    (fun i p => hΩ i p.1 _ (hF.lower_lt i p.1 p.2) (hF.lt_upper i p.1 p.2))
    (U := U) (fun i p => hU i p.1 _ (hF.lower_lt i p.1 p.2) (hF.lt_upper i p.1 p.2))
  exact ⟨N, by rw [hN, hF.bandSet_chartBand]⟩

/-- **Bands in the same regions of a chart lift to isotopic links.**  Let the regions
`a i s < R < b i s` of charts of angle and radius, which may move with the time, lie in the
region of the sheets at every time, with their lifts in the open subset `U` of `ℝ³`.  Two
framed links of `U` that are the lifts to the upper sheet of the annuli swept out by bands with
radii in these regions, `F₀ i` in the charts at the time `0` for the one and `F₁ i` in the
charts at the time `1` for the other, are joined by an isotopy of bands of `U`. -/
theorem bandIsotopic_sheet_chart (h : IsChartRegion Φ a b) (hF₀ : IsBandRadius a b F₀)
    (hF₁ : IsBandRadius a b F₁)
    (hΩ : ∀ i u s R, a i s < R → R < b i s → Φ i (u, s, R) ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i u s R, a i s < R → R < b i s → sheet g 1 (Φ i (u, s, R)) ∈ U)
    {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) =
      sheet g 1 '' ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (0, p)) (fun s => F₀ i (s, -1))
        fun s => F₀ i (s, 1))
    (h1 : Subtype.val '' (N₁ : Set U) =
      sheet g 1 '' ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (1, p)) (fun s => F₁ i (s, -1))
        fun s => F₁ i (s, 1)) :
    N₀.BandIsotopic N₁ := by
  have hmem : ∀ u i p, ∃ R : ℝ, a i p.1 < R ∧ R < b i p.1 ∧
      chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) u p = Φ i (u, p.1, R) := fun u i p =>
    exists_chartHomotopy_eq (Φ i) _ _ (h.lt i) u p
  refine bandIsotopic_sheet (g := g)
    (B := fun u i => chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) u)
    (fun i => h.contDiff_chartHomotopy hF₀ hF₁ i)
    (fun u hu => h.isBandFamily_chartHomotopy hF₀ hF₁ hu) (fun u i p => ?_) (fun u i p => ?_)
    ?_ ?_
  · obtain ⟨R, h1, h2, e⟩ := hmem u i p
    rw [e]
    exact hΩ i u _ R h1 h2
  · obtain ⟨R, h1, h2, e⟩ := hmem u i p
    rw [e]
    exact hU i u _ R h1 h2
  · rw [h0, hF₀.bandSet_chartHomotopy_zero]
  · rw [h1, hF₁.bandSet_chartHomotopy_one]

/-- **Annuli in the same regions of a chart lift to isotopic links.**  Under the hypotheses of
`Surface.StandardModel.bandIsotopic_sheet_chart` on the charts and the regions, two framed
links of `U` that are the lifts to the upper sheet of the annuli between curves of the charts
in these regions, of radii `r₁ i < r₂ i` in the charts at the time `0` for the one and
`R₁ i < R₂ i` in the charts at the time `1` for the other, are joined by an isotopy of bands of
`U`. -/
theorem bandIsotopic_sheet_chartAnnulus (h : IsChartRegion Φ a b) (hr : IsStarRadii a b r₁ r₂)
    (hR : IsStarRadii a b R₁ R₂)
    (hΩ : ∀ i u s R, a i s < R → R < b i s → Φ i (u, s, R) ∈ sheetRegion g)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : ∀ i u s R, a i s < R → R < b i s → sheet g 1 (Φ i (u, s, R)) ∈ U)
    {N₀ N₁ : FramedLink (𝓡 3) U}
    (h0 : Subtype.val '' (N₀ : Set U) =
      sheet g 1 '' ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (0, p)) (r₁ i) (r₂ i))
    (h1 : Subtype.val '' (N₁ : Set U) =
      sheet g 1 '' ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (1, p)) (R₁ i) (R₂ i)) :
    N₀.BandIsotopic N₁ := by
  have hFr := isBandRadius_radiusBand h.contDiff_lower h.contDiff_upper h.periodic_lower
    h.periodic_upper hr
  have hFR := isBandRadius_radiusBand h.contDiff_lower h.contDiff_upper h.periodic_lower
    h.periodic_upper hR
  refine bandIsotopic_sheet_chart h hFr hFR hΩ hU ?_ ?_
  · rw [h0, ← hFr.bandSet_chartBand,
      hr.bandSet_chartBand h.contDiff_lower h.contDiff_upper h.periodic_lower h.periodic_upper]
  · rw [h1, ← hFR.bandSet_chartBand,
      hR.bandSet_chartBand h.contDiff_lower h.contDiff_upper h.periodic_lower h.periodic_upper]

end Surface.StandardModel
