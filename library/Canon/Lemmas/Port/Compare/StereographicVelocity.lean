/-
The derivative of inverse stereographic projection and its determinant.
-/
import Canon.Lemmas.Port.Knot.SphereChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The velocity of inverse stereographic projection

The outward normal followed by the velocities in three directions has the determinant of the
directions times a positive factor: the 3-sphere bounds the ball positively.

## Main results

* `Port.Compare.fderiv_coe_toSphereThree`
* `Port.Compare.det_sphereVelocity`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Port.Compare

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The velocity in `ℝ⁴` of inverse stereographic projection at `p` in the direction `a`. -/
def sphereVelocity (p a : E3) : E4 :=
  !₂[2 * a 0 / (sqLength p + 1) -
      2 * p 0 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * a 1 / (sqLength p + 1) -
      2 * p 1 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * a 2 / (sqLength p + 1) -
      2 * p 2 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2,
    2 * (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) / (sqLength p + 1) ^ 2]

/-- The inverse stereographic projection along a line through `p` has this velocity. -/
theorem hasDerivAt_toSphereThree_line (p a : E3) :
    HasDerivAt (fun u : ℝ => (toSphereThree (p + u • a)).1) (sphereVelocity p a) 0 := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
    (f := fun (u : ℝ) (j : Fin 4) => (toSphereThree (p + u • a)).1 j) 0
    (hasDerivAt_pi.2 fun j => ?_)
  have hx : ∀ k : Fin 3, HasDerivAt (fun u : ℝ => (p + u • a) k) (a k) 0 := fun k => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (a k)).const_add (p k)
  have hq : HasDerivAt (fun u : ℝ => sqLength (p + u • a))
      (2 * (p 0 * a 0 + p 1 * a 1 + p 2 * a 2)) 0 := by
    refine ((((hx 0).pow 2).add ((hx 1).pow 2)).add ((hx 2).pow 2)).congr_deriv ?_
    simp
    ring
  have hd : sqLength p + 1 ≠ 0 := by unfold sqLength; positivity
  have hd' : sqLength (p + (0 : ℝ) • a) + 1 ≠ 0 := by simpa using hd
  fin_cases j
  · refine (((hx 0).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine (((hx 1).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine (((hx 2).const_mul 2).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp
  · refine ((hq.sub_const 1).div (hq.add_const 1) hd').congr_deriv ?_
    simp; field_simp; ring

/-- The outward normal followed by the velocities in three directions: the sphere bounds the ball
positively at every point of space. -/
theorem det_sphereVelocity (p a b c : E3) :
    Matrix.det (Matrix.of ![(toSphereThree p).1.ofLp, (sphereVelocity p a).ofLp,
      (sphereVelocity p b).ofLp, (sphereVelocity p c).ofLp]) =
      8 / (sqLength p + 1) ^ 3 * Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]) := by
  have hd : sqLength p + 1 ≠ 0 := by unfold sqLength; positivity
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sphereVelocity,
    toSphereThree, SphereThree.mk']
  field_simp
  simp only [sqLength]
  ring

/-- The derivative of inverse stereographic projection is the velocity. -/
theorem fderiv_coe_toSphereThree (p a : E3) :
    fderiv ℝ (fun q => (toSphereThree q).1) p a = sphereVelocity p a := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hS : ContDiff ℝ ∞ fun q : E3 => (toSphereThree q).1 :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  refine HasDerivAt.unique ?_ (hasDerivAt_toSphereThree_line p a)
  have hline : HasDerivAt (fun u : ℝ => p + u • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add p
  exact ((hS.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

end Port.Compare

end
