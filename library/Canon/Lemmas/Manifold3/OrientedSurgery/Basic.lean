/-
Orientations and the gluing data of a surgery along a tube.
-/
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# Gluing along a tube: the sign of the gluing matrix

A surgery along a tube `T` of a link `L` in an oriented 3-manifold `Y` is described by a map `e`
of the complement of `L` into the new manifold `M` and by parametrizations `h` of the new solid
tori, matched on each punctured tube by a linear change of the two angular coordinates.  If `T`,
`e` and `h` preserve orientation, the change of coordinates must have positive determinant.  This
is stated here for the bare maps, with no reference to the surgery relation.

## Main results

* `Knot.Tube.conj_preserves_neg`: the conjugate tube reverses orientation, the tube of the reversed
  link preserves it.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot

namespace Tube

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {L : Link (𝓡 3) Y n}

/-- If a parametrization of a tube preserves orientation, the same parametrization of the
conjugate tube reverses it. -/
theorem conj_preserves_neg {T : Tube L} {i : Fin n} {oY : Manifold.Orientation (𝓡 3) Y}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oY (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-oY) (T.conj i) := by
  have hfun : T.conj i = T i ∘ Manifold3.angleChange 1 0 0 (-1) := by
    funext p
    change T i (p.1, (starRingEnd ℂ) p.2) = T i (Manifold3.angleChange 1 0 0 (-1) p)
    rw [Manifold3.angleChange_one_neg_one]
  rw [hfun]
  intro x
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h _))
    (Manifold3.preservesAt_neg_angleChange (by norm_num) x)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))
    (Manifold3.angleChange 1 0 0 (-1)).differentiableAt.mdifferentiableAt

end Tube

end Knot
