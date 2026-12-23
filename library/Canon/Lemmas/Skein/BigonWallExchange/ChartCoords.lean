/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.StandardRibbon
import Canon.Lemmas.Skein.BigonCollarBasic
import Canon.Skein.Bigon

/-!
# The two coordinates of a chart of the strip at a wall

A chart `ψ` of the strip `[0, 1] × ℝ` at a wall is a map of the half-plane into the strip.  This
file reads it in coordinates: the level and the second coordinate of the point `ψ (x₀, x₁)` as
functions of `(x₀, x₁)`, smooth on the closed half-plane `x₀ ≥ 0`.

## Main definitions

* `Skein.Bigon.chartLevel ψ`: the level (the first coordinate in the strip) of `ψ (x₀, x₁)`.
* `Skein.Bigon.chartSecond ψ`: the second coordinate in the strip of `ψ (x₀, x₁)`.

## Main statements

* `Skein.Bigon.contDiffOn_coords_halfChart`: the three coordinates of the chart `(ψ, f)` of the
  thickened strip are smooth on the thickened closed half-plane.
* `Skein.Bigon.contDiffOn_chartLevel_halfPlane`, `Skein.Bigon.contDiffOn_chartSecond_halfPlane`:
  the two coordinates are smooth on the closed half-plane.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- The level (the first coordinate in the strip) of the point `(x₀, x₁)` of a chart `ψ` of the
strip at a wall; points with `x₀ < 0` are read as points with `x₀ = 0`. -/
def chartLevel (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (q : ℝ × ℝ) : ℝ :=
  ((ψ (halfPlanePt q.1 q.2)).1 : ℝ)

/-- The second coordinate in the strip of the point `(x₀, x₁)` of a chart `ψ` of the strip at a
wall. -/
def chartSecond (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (q : ℝ × ℝ) : ℝ :=
  (ψ (halfPlanePt q.1 q.2)).2

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- The level of a point of a chart of the strip lies in `[0, 1]`. -/
theorem chartLevel_mem (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (q : ℝ × ℝ) :
    chartLevel ψ q ∈ Icc (0 : ℝ) 1 :=
  (ψ (halfPlanePt q.1 q.2)).1.2

/-- The three coordinates of the chart `(ψ, f)` of the thickened strip at the point
`((x₀, x₁), h)`. -/
theorem coords_halfChart (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) : coords (halfChart ψ f z) = (chartLevel ψ z.1, chartSecond ψ z.1, f z.2) :=
  rfl

/-- The three coordinates of the chart `(ψ, f)` of the thickened strip are smooth on the
thickened closed half-plane. -/
theorem contDiffOn_coords_halfChart (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ)
    (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (fun z => coords (halfChart ψ f z)) halfZone :=
  contDiffOn_coords_comp ((contMDiff_prodMap_chart hψ hf).comp_contMDiffOn contMDiffOn_halfZonePt)

/-- The level of a chart of the strip is smooth on the closed half-plane. -/
theorem contDiffOn_chartLevel_halfPlane (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ) :
    ContDiffOn ℝ ∞ (chartLevel ψ) {q | 0 ≤ q.1} := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q, (0 : ℝ)) : (ℝ × ℝ) × ℝ) :=
    contDiff_id.prodMk contDiff_const
  exact (contDiff_fst.comp_contDiffOn (contDiffOn_coords_halfChart hψ contDiff_id)).comp
    h0.contDiffOn fun q (hq : (0 : ℝ) ≤ q.1) => hq

/-- The second coordinate of a chart of the strip is smooth on the closed half-plane. -/
theorem contDiffOn_chartSecond_halfPlane (hψ : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ψ) :
    ContDiffOn ℝ ∞ (chartSecond ψ) {q | 0 ≤ q.1} := by
  have h0 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q, (0 : ℝ)) : (ℝ × ℝ) × ℝ) :=
    contDiff_id.prodMk contDiff_const
  exact ((contDiff_fst.comp contDiff_snd).comp_contDiffOn
    (contDiffOn_coords_halfChart hψ contDiff_id)).comp h0.contDiffOn
      fun q (hq : (0 : ℝ) ≤ q.1) => hq

/-- The level of a chart of the strip at a wall is a smooth function of `(x₀, x₁)` where
`x₀ > 0`. -/
theorem contDiffOn_chartLevel (hψ : IsOrientedHalfDisc orientation ψ) :
    ContDiffOn ℝ ∞ (chartLevel ψ) {q | 0 < q.1} :=
  (contDiffOn_chartLevel_halfPlane hψ.1).mono fun q (hq : 0 < q.1) =>
    (le_of_lt hq : (0 : ℝ) ≤ q.1)

/-- The second coordinate of a chart of the strip at a wall is a smooth function of `(x₀, x₁)`
where `x₀ > 0`. -/
theorem contDiffOn_chartSecond (hψ : IsOrientedHalfDisc orientation ψ) :
    ContDiffOn ℝ ∞ (chartSecond ψ) {q | 0 < q.1} :=
  (contDiffOn_chartSecond_halfPlane hψ.1).mono fun q (hq : 0 < q.1) =>
    (le_of_lt hq : (0 : ℝ) ≤ q.1)

end Skein.Bigon
