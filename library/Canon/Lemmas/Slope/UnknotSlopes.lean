/-
The boundary slopes of the unknot.
-/
import Canon.Slope.BoundarySlope
import Canon.Lemmas.Knot.UnknotEssentialSurface
import Canon.Lemmas.Slope.SlopeCurveLoop
import Canon.Lemmas.Slope.UnknotSlope

/-!
# The boundary slopes of the unknot

The boundary circles of an essential surface in the exterior of the unknot do not turn in the
direction of the meridian (`Knot.SphereTube.degree_snd_eq_zero_of_isEssentialSurface`).  In terms
of slopes: the essential surfaces of the exterior of the unknot have boundary slope `0`, and `0`
is the only boundary slope of the unknot.

## Main statements

* `Knot.SphereTube.eq_zero_of_isEssentialSurface`: an essential surface in the exterior of a
  zero-framed tube of the great circle that meets the boundary torus in curves of slope `p/q`
  has `p = 0`.
* `Knot.SphereTube.eq_zero_of_isSlopeSurface`: the same for `Knot.Tube.IsSlopeSurface`.
* `Knot.SphereTube.isBoundarySlope_greatCircle_iff`: `a/b` is a boundary slope of the great
  circle exactly when `a = 0` and `b ≠ 0`.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot.SphereTube

open Manifold3

/-- **Essential surfaces in the exterior of the unknot have boundary slope `0`.**  If an
essential surface of the exterior of a zero-framed tube of the great circle meets the boundary
torus in curves of slope `p/q` in the coordinates of the tube, then `p = 0`. -/
theorem eq_zero_of_isEssentialSurface (T : Tube greatCircle) (hT : T.IsZeroFramed)
    {S : Set ↥T.exterior} (hS : IsEssentialSurface S) {p q : ℤ}
    (hpq : T.HasSlopeCurves (Subtype.val '' S) p q) : p = 0 := by
  obtain ⟨⟨x, hx⟩, hall⟩ := hpq
  obtain ⟨γ, hγinj, hγC, -, hγp⟩ := (hall x hx).exists_loop
  rw [← hγp]
  exact degree_snd_eq_zero_of_isEssentialSurface T hT hS γ hγinj hx hγC

/-- An essential surface of boundary slope `p/q` in the exterior of the unknot has `p = 0`. -/
theorem eq_zero_of_isSlopeSurface (T : Tube greatCircle) {S : Set ↥T.exterior} {p q : ℤ}
    (h : T.IsSlopeSurface (Manifold.sphereOrientation 3) S p q) : p = 0 :=
  eq_zero_of_isEssentialSurface T h.isZeroFramed h.isEssentialSurface h.hasSlopeCurves

/-- **The boundary slopes of the unknot.**  The only boundary slope of the great circle of the
3-sphere is `0`: the ratio `a/b` is a boundary slope exactly when `a = 0` and `b ≠ 0`. -/
theorem isBoundarySlope_greatCircle_iff (a b : ℤ) :
    IsBoundarySlope (Manifold.sphereOrientation 3) greatCircle a b ↔ a = 0 ∧ b ≠ 0 := by
  constructor
  · rintro ⟨hab, p, q, hco, hpq, T, S, hS⟩
    have hp : p = 0 := eq_zero_of_isSlopeSurface T hS
    rw [hp] at hco hpq
    have hq : q ≠ 0 := by
      rintro rfl
      exact not_isCoprime_zero_zero hco
    have ha : a = 0 := by
      rw [mul_zero] at hpq
      exact (mul_eq_zero.1 hpq).resolve_right hq
    exact ⟨ha, fun hb => by rcases hab with h | h <;> simp_all⟩
  · rintro ⟨rfl, hb⟩
    exact isBoundarySlope_greatCircle_zero hb

end Knot.SphereTube
