import Canon.Manifold.TangentFraming
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Closed framed manifolds

A closed framed `n`-manifold, as it enters `n`-framed field theories in the top dimension, is a
compact smooth `n`-manifold without boundary together with a trivialisation of its tangent
bundle.  Its charts take values in a model `I` with corners on `ℝⁿ` and it has no boundary
point: for bordisms the model is the half-space, for `n = 0` it can only be the point.  This is not the `ClosedFramedManifold` of the bordism
category of framed manifolds of dimension one less, which frames the stabilised tangent bundle.

## Main definitions

* `Manifold.ClosedTangentFramed I`: the closed framed `n`-manifolds charted in the model `I`.
-/

open scoped Manifold ContDiff

namespace Manifold

/-- A closed framed `n`-manifold: a compact Hausdorff second countable smooth manifold `carrier`
of dimension `n`, charted in the model `I` on `ℝⁿ` and without boundary, with a
family `framing` of linear isomorphisms from `ℝⁿ` onto its tangent spaces that is a framing, a
trivialisation of its tangent bundle.  It may be empty or disconnected.

See more: lurie-classification-tft-cobordism-hypothesis p.14
See more: lurie-classification-tft-cobordism-hypothesis p.89
Convention: a manifold in the universe of `Type`, charted in any model with corners on `ℝⁿ` with no boundary point, so that one notion serves `𝓡 n` and, for bordisms, `𝓡∂ n`; the framing is a trivialisation of the tangent bundle itself, the source's n-framing in the top dimension, taken continuous. -/
structure ClosedTangentFramed {n : ℕ} {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) where
  /-- The underlying manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [boundarylessManifold : BoundarylessManifold I carrier]
  /-- The isomorphisms from `ℝⁿ` onto the tangent spaces. -/
  framing : (x : carrier) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I x
  /-- They trivialise the tangent bundle. -/
  isTangentFraming : IsTangentFraming framing

namespace ClosedTangentFramed

variable {n : ℕ} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} (X : ClosedTangentFramed I)

instance : TopologicalSpace X.carrier := X.topologicalSpace
instance : T2Space X.carrier := X.t2Space
instance : SecondCountableTopology X.carrier := X.secondCountableTopology
instance : ChartedSpace H X.carrier := X.chartedSpace
instance : IsManifold I ∞ X.carrier := X.isManifold
instance : CompactSpace X.carrier := X.compactSpace
instance : BoundarylessManifold I X.carrier := X.boundarylessManifold

end ClosedTangentFramed

end Manifold
