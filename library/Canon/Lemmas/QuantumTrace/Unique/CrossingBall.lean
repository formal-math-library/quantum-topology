/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ChartFace
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.TangleSkeinStack

/-!
# The oriented ball of a chart of a face

Let `κ` be a smooth map of the plane to the plane of barycentric coordinates which, on the
square `[-4, 4] × [-4, 4]`, is injective with a positive Jacobian and has its values in the
open triangle.  In a face `f₀` of a smooth ideal triangulation of an oriented surface whose
three sides lie on three different edges, the map `κ` is a chart of the surface about the image
of the square, and thickening it gives an oriented coordinate ball of the thickened surface: on
the standard ball the first two coordinates are those of the chart and the third is the height,
scaled by a factor `ρ > 0` about a level `h₀`.

The chart is only controlled on the square, so each of its two coordinates is first compressed
into the interval `(-4, 4)` by `Skein.compressLine`, which is the identity on `[-3, 3]`
(`Skein.faceChart_of_clamp`).

## Main statement

* `Skein.exists_isOrientedBall_of_chart`: the oriented ball of a chart of a face.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {κ : ℝ × ℝ → Fin 3 → ℝ}

/-- **The ball of a chart.**  A smooth map of the plane to the plane of barycentric
coordinates which on the square `[-4, 4] × [-4, 4]` is injective with a positive Jacobian and
has its values in the open triangle gives an oriented ball of the thickened surface: on the
standard ball it is the chart on the first two coordinates, in the face `f₀`, and the third
coordinate is the height, scaled by `ρ` about `h₀`. -/
theorem exists_isOrientedBall_of_chart (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f₀ : F)
    (hκ : ContDiff ℝ ∞ κ) (hinj : InjOn κ (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4))
    (hpos : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4, ∀ i, 0 < κ (u, v) i)
    (hsum : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4,
      κ (u, v) 0 + κ (u, v) 1 + κ (u, v) 2 = 1)
    (hjac : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4, 0 < planeJac κ (u, v))
    (h₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
      ∀ q ∈ standardBall,
        φ q = (lam.arcCurve f₀ (fun _ => κ (q 0, q 1)) 0, h₀ + ρ * q 2) := by
  have hf : Function.Injective (lam.side f₀) := fun k l hkl =>
    (Prod.ext_iff.1 (hside (a₁ := (f₀, k)) (a₂ := (f₀, l)) hkl)).2
  -- the chart of the face, with both coordinates compressed into `(-4, 4)`
  have hm : ∀ x, compressLine 1 x ∈ Icc (-4 : ℝ) 4 := fun x =>
    abs_le.1 ((abs_compressLine_lt one_pos x).le.trans (by norm_num))
  obtain ⟨hψs, hψinj, hψo⟩ := faceChart_of_clamp h hf hκ hinj hpos hsum hjac
    (contDiff_compressLine 1) (contDiff_compressLine 1) (deriv_compressLine_pos one_pos)
    (deriv_compressLine_pos one_pos) hm hm
  -- the thickened chart, with the heights scaled
  have hball : IsOrientedBall (thickenedOrientation o) (fun p : EuclideanSpace ℝ (Fin 3) =>
      (lam.arcCurve f₀ (fun _ => κ (compressLine 1 (p 0), compressLine 1 (p 1))) 0, p 2)) :=
    isOrientedBall_surfaceChart hψs hψo hψinj.injOn
  have hh : ContDiff ℝ ∞ fun z : ℝ => h₀ + ρ * z :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hhd : ∀ z, 0 < deriv (fun z : ℝ => h₀ + ρ * z) z := fun z => by
    have h1 : HasDerivAt (fun z : ℝ => h₀ + ρ * z) ρ z := by
      simpa using ((hasDerivAt_id z).const_mul ρ).const_add h₀
    rw [h1.deriv]
    exact hρ
  refine ⟨_, TangleStack.isOrientedBall_push hball hh hhd, fun q hq => ?_⟩
  change (lam.arcCurve f₀ (fun _ => κ (compressLine 1 (q 0), compressLine 1 (q 1))) 0,
    h₀ + ρ * q 2) = _
  rw [compressLine_of_abs_le one_pos (hq 0), compressLine_of_abs_le one_pos (hq 1)]

end Skein
