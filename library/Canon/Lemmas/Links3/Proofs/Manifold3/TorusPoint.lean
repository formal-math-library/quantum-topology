import Canon.Lemmas.Manifold3.LensSpace.Filling
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.CliffordTorusChart
import Canon.Published3.Topology.CliffordTorus

/-!
# Parametrisations of the Clifford torus

The parametrisation `Published3.cliffordTorusMap` of the Clifford torus by two unit complex numbers
is defined twice more: in the unit sphere of `ℂ²` as `Manifold3.ComplexSphere.torusPoint`, and in
the unit sphere of `ℝ⁴` as `FurtherProofs.RationalSurgery.Manifold3.cliffordTorusMap`.

## Main results

* `torusPoint_agreement`: the parametrisation in the sphere of `ℂ²`.
* `cliffordTorusMap_agreement`: the parametrisation in the sphere of `ℝ⁴`.
-/

namespace Published3.Links.CliffordTorus

/-- **The parametrisation in the sphere of `ℝ⁴` agrees**. -/
theorem cliffordTorusMap_agreement :
    FurtherProofs.RationalSurgery.Manifold3.cliffordTorusMap = Published3.cliffordTorusMap := by
  refine ContinuousMap.ext fun p => Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [Published3.cliffordTorusMap, FurtherProofs.RationalSurgery.Manifold3.cliffordTorusMap,
      div_eq_inv_mul]

/-- **The parametrisation in the sphere of `ℂ²` agrees**: in the real coordinates of `ℂ²` the point
`Manifold3.ComplexSphere.torusPoint a b` is the point `Published3.cliffordTorusMap (a, b)`. -/
theorem torusPoint_agreement (a b : Circle) :
    Manifold3.complexSphereHomeomorph (Manifold3.ComplexSphere.torusPoint a b) =
      Published3.cliffordTorusMap (a, b) := by
  rw [← cliffordTorusMap_agreement]
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [Manifold3.coe_complexSphereHomeomorph]
  fin_cases i <;>
    simp [FurtherProofs.RationalSurgery.Manifold3.cliffordTorusMap,
      Manifold3.ComplexSphere.torusPoint_zero, Manifold3.ComplexSphere.torusPoint_one]

end Published3.Links.CliffordTorus
