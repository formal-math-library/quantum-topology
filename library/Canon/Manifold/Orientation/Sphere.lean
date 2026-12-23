/-
The standard orientation of the unit sphere.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# The standard orientation of the sphere

The unit sphere `Sⁿ = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, with Mathlib's
manifold structure, is oriented as the boundary of the unit ball, outward normal first.

## Main definitions

* `Manifold.sphereForm n x`: the volume form at `x`,
  `(v₁, …, vₙ) ↦ det (x, dι v₁, …, dι vₙ)`.
* `Manifold.sphereOrientation n`: the standard orientation of `Sⁿ`, the ray of the volume form
  at each point.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold

/-- The volume form of the unit sphere `Sⁿ` of `ℝⁿ⁺¹` at the point `x`: the alternating `n`-form
on the tangent space at `x` sending tangent vectors `v₁, …, vₙ` to the determinant, in the
standard basis of `ℝⁿ⁺¹`, of the vectors `x, dι v₁, …, dι vₙ`, where `dι` is the derivative at
`x` of the inclusion `ι` of the sphere into `ℝⁿ⁺¹`.  The form is indexed by
`Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))`, identified with `Fin n`. -/
def sphereForm (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1) :
    TangentSpace (𝓡 n) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ :=
  (((EuclideanSpace.basisFun (Fin n.succ) ℝ).toBasis.det.curryLeft
      (x : EuclideanSpace ℝ (Fin n.succ))).compLinearMap
    (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1 →
      EuclideanSpace ℝ (Fin n.succ)) x).toLinearMap).domDomCongr
    (finCongr finrank_euclideanSpace_fin.symm)

/-- The volume form of the sphere vanishes nowhere: the position vector and the images of a
basis of the tangent space form a basis of the ambient space. -/
theorem sphereForm_ne_zero (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1) :
    sphereForm n x ≠ 0 :=
  curryLeft_compLinearMap_mvfderiv_coe_sphere_ne_zero n x _ (by simp [Basis.det_ne_zero]) _
    (by simp) _

/-- The volume form of the sphere is continuous when read in charts. -/
theorem continuousAt_sphereForm (n : ℕ) (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :
    ContinuousAt (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1 =>
      sphereForm n x fun i => tangentCoordChange (𝓡 n) x₀ x x (v i)) x₀ :=
  continuousAt_curryLeft_compLinearMap_mvfderiv_coe_sphere n _ _ (by fun_prop) _ x₀ v

/-- The standard orientation of the unit sphere `Sⁿ` of `ℝⁿ⁺¹`, that of the boundary of the unit
ball with the outward normal first: tangent vectors `v₁, …, vₙ` at a point `x` of the sphere
form a positively oriented basis of the tangent space exactly when `x, dι v₁, …, dι vₙ` is a
positively oriented basis of `ℝⁿ⁺¹` for its standard orientation, that is, when the determinant
of these vectors in the standard basis is positive.  Here `dι` is the derivative of the
inclusion of the sphere into `ℝⁿ⁺¹`.  The orientation at `x` is the ray of the alternating
form `Manifold.sphereForm n x`.

See more: watanabe-smale-conjecture-disproof p.6
See more: kmos-monopoles-lens-space-surgeries p.10
Convention: the unit sphere about the origin (Mathlib's sphere manifold), outward normal first, so the circle is oriented counterclockwise; the sphere of centre `c` and radius `r > 0` is its image under `x ↦ c + r • x`, which carries this orientation to the outward-normal-first one. -/
def sphereOrientation (n : ℕ) :
    Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n.succ)) 1) where
  toFun x := rayOfNeZero ℝ (sphereForm n x) (sphereForm_ne_zero n x)
  locally_const := eventually_map_tangentCoordChange_rayOfNeZero (sphereForm n)
    (sphereForm_ne_zero n) (continuousAt_sphereForm n)

end Manifold
