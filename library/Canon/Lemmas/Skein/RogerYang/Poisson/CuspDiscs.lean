/-
Discs round the punctures which hold the edges of a triangulation as radii.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.ChartBall
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Teichmuller.MondelloBracket

/-!
# Cusp discs of a triangulation

A disc round the puncture of a corner, opened so that the corners there are equal sectors and the
first side of the corner is the radius of angle `0`, smooth away from the centre.

## Main definition

* `Skein.RogerYang.Poisson.IsCuspDiscs o T D ξ`.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {U : TopologicalSpace.Opens Sbar} {F E : Type*}

/-- `D p` is a positively oriented disc round the puncture of the corner `p`, smooth off its
centre, in which the corners round the puncture are equal sectors, and `ξ p` reads the sector of
`p` in its triangle, the first side at angle `0` and the second at angle `1`. -/
structure IsCuspDiscs (o : Manifold.Orientation (𝓡 2) Sbar)
    (T : Surface.IdealTriangulation U F E) (D : F × Fin 3 → ℂ → Sbar)
    (ξ : F × Fin 3 → ℝ × ℝ → Surface.idealTriangle) : Prop where
  centre_notMem : ∀ p, D p 0 ∉ U
  mem : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → D p z ∈ U
  continuousOn : ∀ p, ContinuousOn (D p) (ball 0 1)
  injOn : ∀ p, InjOn (D p) (ball 0 1)
  contMDiffOn : ∀ p, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (D p) (ball 0 1 \ {0})
  injective_mfderiv : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D p) z)
  positive : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
    (Manifold.Orientation.euclidean 2).PreservesAt o (D p ∘ planeC) (planeC.symm z)
  turn : ∀ p, ∀ z ∈ ball (0 : ℂ) 1, D (Teichmuller.cornerSucc T p) z = D p
    (Complex.exp (((2 * Real.pi / Function.minimalPeriod (Teichmuller.cornerSucc T) p : ℝ) : ℂ) *
      Complex.I) * z)
  disjoint : ∀ p q, (¬ ∃ m, (Teichmuller.cornerSucc T)^[m] p = q) →
    Disjoint (D p '' ball 0 1) (D q '' ball 0 1)
  continuousOn_sector : ∀ p, ContinuousOn (ξ p) (Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  apply_sector : ∀ p, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1, D p ((r : ℂ) * Complex.exp
      (((2 * Real.pi * θ / Function.minimalPeriod (Teichmuller.cornerSucc T) p : ℝ) : ℂ) *
        Complex.I)) = (T.faceMap p.1 (ξ p (r, θ)) : Sbar)
  sector_start : ∀ p, ∀ r ∈ Ioo (0 : ℝ) 1, (ξ p (r, 0) : Fin 3 → ℝ) (p.2 + 1) = r / 4 ∧
    (ξ p (r, 0) : Fin 3 → ℝ) (p.2 + 2) = 0
  sector_end : ∀ p, ∀ r ∈ Ioo (0 : ℝ) 1, (ξ p (r, 1) : Fin 3 → ℝ) (p.2 + 1) = 0 ∧
    (ξ p (r, 1) : Fin 3 → ℝ) (p.2 + 2) = r / 4

end Skein.RogerYang.Poisson
