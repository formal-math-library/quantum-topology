/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.Wall.HalfBallOff
import Canon.Lemmas.SurfaceDiagram.PlaneChart

/-!
# Coordinates of a curve leaving the boundary, in an oriented chart at the boundary

An oriented chart `ψ` at the boundary of a surface is a local diffeomorphism also at the points
of the boundary line of the half-plane.  So a smooth curve of the surface which starts at a
point `ψ (0, y₀)` is, near its start, the image under `ψ` of a smooth curve `(X, Y)` of the
half-plane; the coordinate functions extend to smooth functions on the line by Seeley's
theorem.

## Main results

* `Skein.IsOrientedHalfDisc.isLocalDiffeomorphAt`: an oriented chart at the boundary is a local
  diffeomorphism at every point of the half-plane.
* `Skein.IsOrientedHalfDisc.exists_coords`: the coordinates of a curve starting on the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}

/-- An oriented chart at the boundary of a surface is a local diffeomorphism at every point of
the half-plane, also at the points of its boundary line. -/
theorem IsOrientedHalfDisc.isLocalDiffeomorphAt (hψ : IsOrientedHalfDisc o ψ)
    (x : EuclideanHalfSpace 2) : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ ψ x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hψ.1
    (Surface.AnnulusExtension.bijective_mfderiv_of_preserves hψ.2.1 x)
    (Filter.Eventually.of_forall fun y hy =>
      (hψ.2.2.2 y).2 ((SurfaceDiagram.isBoundaryPoint_halfSpace_iff y).1 hy))

/-- **Coordinates of a curve starting on the boundary.**  Let `γ` be a curve of the surface,
smooth on `[0, w₀]`, which starts at the point `ψ (0, y₀)` of an oriented chart `ψ` at the
boundary.  Then on some `[0, w]` it is the image under `ψ` of a curve `(X, Y)` of the half-plane
with smooth coordinate functions, `X 0 = 0`, `Y 0 = y₀`. -/
theorem IsOrientedHalfDisc.exists_coords (hψ : IsOrientedHalfDisc o ψ) {γ : ℝ → S} {w₀ : ℝ}
    (hw₀ : 0 < w₀) (hγ : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 w₀)) {y₀ : ℝ}
    (h0 : γ 0 = ψ (halfPlanePt 0 y₀)) :
    ∃ (w : ℝ) (X Y : ℝ → ℝ), 0 < w ∧ w ≤ w₀ ∧ ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ X 0 = 0 ∧
      Y 0 = y₀ ∧ ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ X τ ∧ γ τ = ψ (halfPlanePt (X τ) (Y τ)) := by
  obtain ⟨Φ, hq₀, hΦ⟩ := hψ.isLocalDiffeomorphAt (halfPlanePt 0 y₀)
  have hmem : γ 0 ∈ Φ.target := by
    rw [h0, hΦ hq₀]
    exact Φ.map_source hq₀
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w₀ := ⟨le_rfl, hw₀.le⟩
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) w₀] 0, γ τ ∈ Φ.target :=
    (hγ.continuousOn 0 h00).eventually (Φ.open_target.mem_nhds hmem)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set w : ℝ := min (ε / 2) w₀ with hwdef
  have hw : 0 < w := lt_min (by positivity) hw₀
  have hww₀ : w ≤ w₀ := min_le_right _ _
  have hsub : Icc (0 : ℝ) w ⊆ Icc (0 : ℝ) w₀ := Icc_subset_Icc le_rfl hww₀
  have hwγ : ∀ τ ∈ Icc (0 : ℝ) w, γ τ ∈ Φ.target := by
    intro τ hτ
    refine hball ?_ (hsub hτ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    linarith [hτ.2, min_le_left (ε / 2) w₀]
  -- the curve read in the chart
  set q : ℝ → EuclideanHalfSpace 2 := fun τ => Φ.invFun (γ τ) with hq
  have hqs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ q (Icc (0 : ℝ) w) :=
    Φ.contMDiffOn_invFun.comp (hγ.mono hsub) hwγ
  have hval : ContDiffOn ℝ ∞ (fun τ => (q τ).val) (Icc (0 : ℝ) w) := fun τ hτ =>
    HalfPlaneBand.contMDiffWithinAt_halfSpace_iff.1 (hqs τ hτ)
  have hψq : ∀ τ ∈ Icc (0 : ℝ) w, ψ (q τ) = γ τ := by
    intro τ hτ
    exact (hΦ (Φ.map_target (hwγ τ hτ))).trans (Φ.right_inv (hwγ τ hτ))
  have hq0 : q 0 = halfPlanePt 0 y₀ := by
    show Φ.invFun (γ 0) = _
    rw [h0, hΦ hq₀]
    exact Φ.left_inv hq₀
  obtain ⟨X, hX, hXe⟩ := KRel.exists_contDiff_extension_Icc hw
    ((contDiff_euclideanCoord 0).comp_contDiffOn hval)
  obtain ⟨Y, hY, hYe⟩ := KRel.exists_contDiff_extension_Icc hw
    ((contDiff_euclideanCoord 1).comp_contDiffOn hval)
  have h0w : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  refine ⟨w, X, Y, hw, hww₀, hX, hY, ?_, ?_, fun τ hτ => ?_⟩
  · rw [hXe 0 h0w]
    show (q 0).val 0 = 0
    rw [hq0, halfPlanePt_val_zero, max_self]
  · rw [hYe 0 h0w]
    show (q 0).val 1 = y₀
    rw [hq0, halfPlanePt_val_one]
  · have hXτ : X τ = (q τ).val 0 := hXe τ hτ
    have hYτ : Y τ = (q τ).val 1 := hYe τ hτ
    have hnn : 0 ≤ X τ := by
      rw [hXτ]
      exact (q τ).property
    refine ⟨hnn, ?_⟩
    rw [← hψq τ hτ]
    congr 1
    refine halfPlane_ext ?_ ?_
    · rw [halfPlanePt_val_zero, max_eq_left hnn, hXτ]
    · rw [halfPlanePt_val_one, hYτ]

end Skein
