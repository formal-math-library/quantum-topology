/-
The sphere theorem for orientable piecewise-linear 3-manifolds.
-/
import Canon.PL.Groupoid
import Canon.PL.Map
import Canon.PL.Orientable
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The sphere theorem

The statement of the sphere theorem of Papakyriakopoulos and Whitehead for an orientable
piecewise-linear 3-manifold `M`: a charted space over the closed half-space
`EuclideanHalfSpace 3` whose coordinate changes lie in `PL.plGroupoid (𝓡∂ 3)`, possibly with
boundary.  The piecewise-linear 2-sphere is the unit sphere `Metric.sphere 0 1` of `Fin 3 → ℝ`,
whose norm is the supremum norm, so that it is the surface of a cube.
-/

open scoped Manifold

namespace Manifold3

/-- **Sphere theorem.**  Let `M` be an orientable piecewise-linear 3-manifold, Hausdorff and
second countable.  If the second homotopy group of `M` at some base point is not trivial, then
there is an injective piecewise-linear map from the 2-sphere into `M` that is not null-homotopic.

No compactness or connectedness of `M` is assumed, and `M` may have boundary.

Catalogue: qt-thm-sphere-theorem
Convention: the piecewise-linear 2-sphere is the unit sphere of three-space in the supremum norm, the boundary of a cube, the standard PL model of the 2-sphere.
First proved or stated (we believe): Papakyriakopoulos (1957), On Dehn's lemma and the asphericity of knots; general form: Whitehead (1958), On 2-spheres in 3-manifolds. -/
theorem sphere_theorem {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [PL.IsPLManifold (𝓡∂ 3) M]
    (hM : PL.IsOrientableB (𝓡∂ 3) M) (x : M) (hπ : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ g : C(Metric.sphere (0 : Fin 3 → ℝ) 1, M),
      PL.IsPLMap (𝓡∂ 3) g ∧ Function.Injective g ∧ ¬ g.Nullhomotopic := sorry

end Manifold3
