/-
The solid torus as an orientable 3-manifold and as a Seifert fibred space.
-/
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Manifold3.Models.Standard

/-!
# The solid torus as a Seifert fibred space

The solid torus in the form `Metric.closedBall (0 : ℂ) 1 × Circle`, on which the model fibrations
`Manifold3.fibredSolidTorus` live, is an orientable 3-manifold in the sense of
`Manifold3.IsOrientableManifold`: it is homeomorphic to `Manifold3.SolidTorus`, which is oriented
over the half-space in `Canon.Manifold3.Models.Standard`.  Hence its product fibration is a
Seifert fibration.  These serve as concrete examples in tests.

* `Manifold3.isOrientableManifold_solidTorus`: the solid torus is an orientable 3-manifold.
* `Manifold3.nonempty_seifertFibration_solidTorus`: it admits a Seifert fibration.
-/

namespace Manifold3

/-- The solid torus `D² × S¹` is an orientable 3-manifold. -/
theorem isOrientableManifold_solidTorus :
    IsOrientableManifold (Metric.closedBall (0 : ℂ) 1 × Circle) :=
  (IsOrientableManifold.of_isOrientable SolidTorus.isOrientable).of_homeomorph
    SolidTorus.toComplexModel

/-- The solid torus `D² × S¹` admits a Seifert fibration: the product fibration, all of whose
fibres are regular. -/
theorem nonempty_seifertFibration_solidTorus :
    Nonempty (SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)) :=
  ⟨SeifertFibration.prodCircle hasDiscNhds_closedBall isOrientableManifold_solidTorus⟩

end Manifold3
