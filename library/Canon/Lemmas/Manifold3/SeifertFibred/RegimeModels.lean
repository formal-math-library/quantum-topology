import Canon.Lemmas.Manifold3.SeifertFibred.Regime
import Canon.Lemmas.Manifold3.OpenSolidTorus
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# Some orientable 3-manifolds

The 3-sphere, the 3-torus and the open solid torus `ℂ × S¹`, in the forms used for Seifert
fibrations, are orientable 3-manifolds in the sense of `Manifold3.IsOrientableManifold`: each is
homeomorphic to a manifold charted over the half-space of dimension 3 that carries an
orientation.

* `Manifold3.isOrientableManifold_circle_prod`: the product of the circle with an orientable
  surface over the half-plane.
* `Manifold3.isOrientableManifold_sphere`, `Manifold3.isOrientableManifold_torus3`,
  `Manifold3.isOrientableManifold_complex_prod_circle`.
-/

open scoped Manifold

namespace Manifold3

/-- The product of the circle with an orientable surface charted over the half-plane, with or
without boundary, is an orientable 3-manifold. -/
theorem isOrientableManifold_circle_prod {P : Type*} [TopologicalSpace P] [T2Space P]
    [SecondCountableTopology P] [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) 1 P]
    (h : Manifold.IsOrientableB (𝓡∂ 2) P) : IsOrientableManifold (Circle × P) :=
  ⟨inferInstance, inferInstance, exists_isOrientable_circle_prod h⟩

/-- The 3-sphere, the unit sphere of `ℝ⁴`, is an orientable 3-manifold. -/
theorem isOrientableManifold_sphere :
    IsOrientableManifold (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (IsOrientableManifold.of_isOrientable
    ⟨Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)⟩).of_homeomorph
    (Manifold.OverHalfSpace.diffeomorph 3
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1).toHomeomorph.symm

/-- The 3-torus `(S¹ × S¹) × S¹` is an orientable 3-manifold. -/
theorem isOrientableManifold_torus3 : IsOrientableManifold ((Circle × Circle) × Circle) :=
  (isOrientableManifold_circle_prod Manifold.TorusOverHalfSpace.isOrientable).of_homeomorph
    ((((Homeomorph.refl Circle).prodCongr
      Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm).trans
        (Homeomorph.prodAssoc Circle Circle Circle).symm))

/-- The open solid torus `ℂ × S¹` is an orientable 3-manifold. -/
theorem isOrientableManifold_complex_prod_circle : IsOrientableManifold (ℂ × Circle) :=
  ⟨inferInstance, inferInstance, exists_isOrientable_complex_prod_circle⟩

end Manifold3
