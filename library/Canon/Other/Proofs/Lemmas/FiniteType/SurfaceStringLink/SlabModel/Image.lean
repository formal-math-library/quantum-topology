import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Profiles
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.Profile

/-!
# Regions of a thickened surface that follow a half plane with bands

A region of the cylinder over a band surface follows the bands if it holds the cylinder over the
half plane below height `1 / 16` and, at its level, the middle of each band down to that height,
lies over the closed half plane below height one and the bands at their levels, and is stable under
squeezing feet and bands towards their middles and under moving down in the half plane.

## Main definitions

* `Canon.BandSurface.IsBandImage`
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon.BandSurface

open SlabModel
open SurfaceStringLink (cylinderPoint)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- The region follows the half plane and the bands of the band surface at their levels. -/
structure IsBandImage (B : BandSurface I x) (T : Set (S × unitInterval)) : Prop where
  lower : ∀ w : ℂ, w.im ≤ 1 / 16 → ∀ u ∈ Ioo (0 : ℝ) 1, cylinderPoint (B.disc w) u ∈ T
  foot_mem : ∀ q b (w : ℂ), |w.re - B.foot q b| < B.width / 2 → w.im ∈ Ioc (1 / 16 : ℝ) 1 →
    ∀ u ∈ bandHeights q, cylinderPoint (B.disc w) u ∈ T
  band_mem : ∀ q (z : ℂ), z.re ∈ Ioo (0 : ℝ) 1 → |z.im| < 1 / 2 → ∀ u ∈ bandHeights q,
    cylinderPoint (B.band q z) u ∈ T
  cases : ∀ a ∈ T,
    (∃ w u, w.im ≤ 1 ∧ u ∈ Ioo (0 : ℝ) 1 ∧ a = cylinderPoint (B.disc w) u ∧
      (1 / 4 < w.im → ∃ q, u ∈ bandHeights q ∧
        (2 / 3 < w.im → ∃ b, |w.re - B.foot q b| < B.width))) ∨
    ∃ q z u, z ∈ bandStrip ∧ z.re ∈ Ioo (0 : ℝ) 1 ∧ u ∈ bandHeights q ∧
      a = cylinderPoint (B.band q z) u
  squeeze_foot : ∀ q b (w : ℂ), ∀ u ∈ Ioo (0 : ℝ) 1, w.im ∈ Ioc (2 / 3 : ℝ) 1 →
    |w.re - B.foot q b| < B.width → cylinderPoint (B.disc w) u ∈ T → ∀ c ∈ Icc (0 : ℝ) 1,
      cylinderPoint (B.disc ⟨B.foot q b + c * (w.re - B.foot q b), w.im⟩) u ∈ T
  squeeze_band : ∀ q (z : ℂ), ∀ u ∈ bandHeights q, z ∈ bandStrip → z.re ∈ Ioo (0 : ℝ) 1 →
    cylinderPoint (B.band q z) u ∈ T → ∀ c ∈ Icc (0 : ℝ) 1,
      cylinderPoint (B.band q ⟨z.re, c * z.im⟩) u ∈ T
  descend : ∀ w : ℂ, ∀ u ∈ Ioo (0 : ℝ) 1, w.im ≤ 1 → cylinderPoint (B.disc w) u ∈ T →
    (w.im ≤ 73 / 100 ∨ ∀ q b, |w.re - B.foot q b| < B.width → |w.re - B.foot q b| < B.width / 2) →
      ∀ v ≤ w.im, cylinderPoint (B.disc ⟨w.re, v⟩) u ∈ T

end Canon.BandSurface
