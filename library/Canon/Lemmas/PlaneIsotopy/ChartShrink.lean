/-
An isotopy of a surface that shrinks a coordinate disc.
-/
import Canon.Lemmas.PlaneIsotopy.Implant
import Canon.Lemmas.PlaneIsotopy.Radial

/-!
# Shrinking a coordinate disc of a surface

A coordinate disc of a surface is shrunk onto a concentric one by an isotopy of the surface.

## Main results

* `Skein.Fibred.exists_isotopy_shrink`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **Shrinking a coordinate disc.**  Let `e` be a system of smooth local coordinates
of the surface `F`, with values in the plane, whose image contains the closed unit disc, and let
`0 < ρ ≤ 1`.  There is an isotopy of the surface (a diffeomorphism `Φ` of `ℝ × F` which preserves
the time and is the identity at the time `0`) which at the time `1` is, on the closed unit disc
of the coordinates, the homothety of ratio `ρ`. -/
theorem exists_isotopy_shrink [T2Space F]
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ e.symm e.target)
    (hball : Metric.closedBall 0 1 ⊆ e.target) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ Φ : (ℝ × F) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × F),
      (∀ x, (Φ x).1 = x.1) ∧ (∀ y, Φ (0, y) = (0, y)) ∧
      ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Φ (1, e.symm v)).2 = e.symm (ρ • v) := by
  -- a larger closed disc in the image of the coordinates
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_thickening_subset_open
      e.open_target hball
  have hR : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + δ / 2) ⊆ e.target := by
    refine subset_trans ?_ hthick
    rw [thickening_closedBall hδ zero_le_one]
    exact Metric.closedBall_subset_ball (by linarith)
  obtain ⟨G, hG1, hG0, hGK, hGr, -⟩ :=
    PlaneIsotopy.exists_radial_isotopy hρ hρ1 one_pos (show (1 : ℝ) < 1 + δ / 2 by linarith)
  obtain ⟨Φ, hΦ1, hΦ0, -, hΦe⟩ := PlaneIsotopy.exists_isotopy_of_chart e he he'
    (isCompact_closedBall _ _) hR G hG1 hG0 hGK
  refine ⟨Φ, hΦ1, hΦ0, fun v hv => ?_⟩
  have hvt : v ∈ e.target := hball hv
  obtain ⟨h1, h2⟩ := hΦe 1 (e.symm v) (e.map_target hvt)
  rw [e.right_inv hvt, hGr v hv] at h2
  have h3 : e (Φ (1, e.symm v)).2 = ρ • v := h2
  rw [← h3, e.left_inv h1]

end Skein.Fibred
