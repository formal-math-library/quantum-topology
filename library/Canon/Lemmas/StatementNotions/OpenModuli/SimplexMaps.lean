/-
Smoothness of the affine maps of extended simplices.
-/
import Canon.Lemmas.StableMappingClass.Classifying.SimplexPoint
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth maps between extended simplices

The extended simplex is a manifold with one affine chart.  Its inclusion in the ambient space, the
projection of the ambient space onto it and the maps induced by maps of vertices are smooth.

## Main results

* `StatementNotions.OpenModuli.contMDiff_simplexVal`
* `StatementNotions.OpenModuli.contMDiff_simplexPoint`
* `StatementNotions.OpenModuli.contMDiff_simplexMap`
-/

open scoped Manifold ContDiff
open StableMappingClass.Classifying (simplexPoint contDiff_simplexPoint simplexPoint_val)

noncomputable section

namespace StatementNotions.OpenModuli

variable {m n : ℕ}

instance : PathConnectedSpace (ExtendedSimplex n) :=
  (ExtendedSimplex.chart n).symm.surjective.pathConnectedSpace
    (ExtendedSimplex.chart n).symm.continuous

/-- The affine chart is smooth. -/
theorem contMDiff_simplexChart : ContMDiff (𝓡 n) (𝓡 n) ∞ (ExtendedSimplex.chart n) :=
  contMDiffOn_univ.1 (contMDiffOn_chart (I := 𝓡 n) (x := (ExtendedSimplex.chart n).symm 0))

/-- The inverse of the affine chart is smooth. -/
theorem contMDiff_simplexChart_symm :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (ExtendedSimplex.chart n).symm :=
  contMDiffOn_univ.1 (contMDiffOn_chart_symm (I := 𝓡 n) (x := (ExtendedSimplex.chart n).symm 0))

/-- The inclusion in the ambient space is smooth. -/
theorem contMDiff_simplexVal : ContMDiff (𝓡 n) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
    (Subtype.val : ExtendedSimplex n → Fin (n + 1) → ℝ) := by
  have h : ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin n) => ((ExtendedSimplex.chart n).symm s).1 :=
    contDiff_pi.2 fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · show ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin n) => 1 - ∑ i, s i
        fun_prop
      · show ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin n) => s j
        fun_prop
  refine (h.contMDiff.comp contMDiff_simplexChart).congr fun t => ?_
  simp

/-- The projection of the ambient space is smooth. -/
theorem contMDiff_simplexPoint :
    ContMDiff 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡 n) ∞ (simplexPoint (l := n)) := by
  have h : ContDiff ℝ ∞ fun v : Fin (n + 1) → ℝ => ExtendedSimplex.chart n (simplexPoint v) := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.2 fun j => ?_)
    exact (contDiff_apply ℝ ℝ j.succ).comp contDiff_simplexPoint
  refine (contMDiff_simplexChart_symm.comp h.contMDiff).congr fun t => ?_
  simp

/-- The map of extended simplices induced by a map of vertices is smooth. -/
theorem contMDiff_simplexMap (f : Fin (m + 1) → Fin (n + 1)) :
    ContMDiff (𝓡 m) (𝓡 n) ∞ (ExtendedSimplex.map f) := by
  have h : ContDiff ℝ ∞ (FunOnFinite.linearMap ℝ ℝ f) :=
    (LinearMap.toContinuousLinearMap (FunOnFinite.linearMap ℝ ℝ f)).contDiff
  refine (contMDiff_simplexPoint.comp (h.contMDiff.comp contMDiff_simplexVal)).congr fun t => ?_
  exact (simplexPoint_val (ExtendedSimplex.map f t)).symm

end StatementNotions.OpenModuli

end
