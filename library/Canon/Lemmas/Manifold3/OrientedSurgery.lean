/-
Orientations and the gluing data of a surgery along a tube.
-/
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubeOrientation

/-!
# Gluing along a tube: the sign of the gluing matrix

A surgery along a tube `T` of a link `L` in an oriented 3-manifold `Y` is described by a map `e`
of the complement of `L` into the new manifold `M` and by parametrizations `h` of the new solid
tori, matched on each punctured tube by a linear change of the two angular coordinates.  If `T`,
`e` and `h` preserve orientation, the change of coordinates must have positive determinant.  This
is stated here for the bare maps, with no reference to the surgery relation.

## Main results

* `Manifold3.det_pos_of_tube_gluing`: the determinant of the change of angular coordinates is
  positive.
* `Knot.Tube.preserves_sphereOrientation_iff`: in the 3-sphere a parametrization of a tube
  preserves orientation exactly when its frame determinant is positive.
* `Knot.SphereTube.preserves_sphereOrientation`: the standard tubes of the great circle preserve
  orientation.
* `Knot.Tube.conj_preserves_neg`, `Knot.Tube.rev_preserves`: the conjugate tube reverses
  orientation, the tube of the reversed link preserves it.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- Let `T` be a tube of a link `L` in `Y` whose `i`-th parametrization preserves orientation,
let `e` be a smooth orientation-preserving map of the complement of `L` into `M`, and let `h` be
a smooth orientation-preserving map of `ℝ × ℂ` into `M`.  If `e` carries the point
`T i (b θ + a t, exp (u + (d θ + c t) i))` to `h (t, exp (u + θ i))` for all real `t`, `u`, `θ`,
and `a d - b c` is not zero, then `a d - b c` is positive. -/
theorem det_pos_of_tube_gluing {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (i : Fin n)
    {oY : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation I' M}
    (hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      oY (T i))
    {e : L.complement → M} (hes : ContMDiff (𝓡 3) I' ∞ e)
    {oU : Manifold.Orientation (𝓡 3) L.complement} (hU : oU.Preserves oY Subtype.val)
    (he : oU.Preserves oM e) {h : ℝ × ℂ → M} (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) I' ∞ h)
    (hh : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves oM h)
    {a b c d : ℝ}
    (hcompat : ∀ (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i (b * θ + a * t,
        Complex.exp ((u : ℂ) + ((d * θ + c * t : ℝ) : ℂ) * Complex.I)) →
      e y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hdet : a * d - b * c ≠ 0) : 0 < a * d - b * c := by
  refine det_pos_of_gluing (x := 0) (T := T i) (e := e) (h := h) (hT _)
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hU he hes (hh _)
    (hhs.mdifferentiableAt (by simp)) ?_ ?_ hdet
  · exact T.mem_complement i _ (Complex.exp_ne_zero _)
  · intro x' y hy
    have hx' : x' = (x'.1, ((x'.2.re : ℝ) : ℂ) + ((x'.2.im : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]
    rw [hx', expCoord_angleChange] at hy
    have h1 := hcompat y x'.1 x'.2.re x'.2.im hy
    rw [h1]
    simp [expCoord]

end Manifold3

namespace Knot

/-- A parametrization of a tube of a link in the 3-sphere carries the standard orientation of
`ℝ × ℂ` to the standard orientation of the sphere exactly when its frame determinant is positive
at every point. -/
theorem Tube.preserves_sphereOrientation_iff {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        (Manifold.sphereOrientation 3) (T i) ↔
      ∀ x, 0 < Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x :=
  forall_congr' fun x => Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    (((T.contMDiff_self i) x).mdifferentiableAt (by simp))

/-- The standard tubes of the great circle of the 3-sphere, with any number of twists, carry the
standard orientation of `ℝ × ℂ` to the standard orientation of the sphere. -/
theorem SphereTube.preserves_sphereOrientation (k : ℤ) (i : Fin 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (SphereTube.tube k i) :=
  (Tube.preserves_sphereOrientation_iff _ i).2 (SphereTube.frameDet_tube_pos k i)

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

/-- If a parametrization of a tube preserves orientation, so does the same parametrization of
the tube of the reversed link. -/
theorem rev_preserves {T : Tube L} {i : Fin n} {oY : Manifold.Orientation (𝓡 3) Y}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oY (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      oY (T.rev i) := by
  have hfun : T.rev i = T i ∘ Manifold3.angleChange (-1) 0 0 (-1) := by
    funext p
    change T i (-p.1, (starRingEnd ℂ) p.2) = T i (Manifold3.angleChange (-1) 0 0 (-1) p)
    rw [Manifold3.angleChange_neg_one_neg_one]
  rw [hfun]
  intro x
  exact Manifold.Orientation.PreservesAt.comp (h _)
    (Manifold3.preservesAt_angleChange (by norm_num) x)
    ((T.contMDiff_self i).mdifferentiableAt (by simp))
    (Manifold3.angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt

end Tube

end Knot
