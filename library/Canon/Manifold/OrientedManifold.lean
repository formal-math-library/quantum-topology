import Canon.Manifold.Orientation

/-!
# Oriented manifolds

An oriented manifold is a smooth manifold together with a chosen orientation of its tangent
bundle.  `Manifold.OrientedManifold I` is the type of such manifolds modelled on `I`, a model
with corners on a real vector space of finite dimension; the orientation is a
`Manifold.Orientation`, an orientation of every tangent space that is locally constant in charts.
-/

open scoped Manifold ContDiff

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An oriented manifold modelled on `I`, a model with corners on a real vector space of finite
dimension: a smooth manifold, Hausdorff and second countable, together with a chosen orientation
of its tangent bundle.  The source takes this orientation to be a homotopy class of trivialisations
`∧ⁿ(TM) ≅ M × ℝ` of the top exterior power.  These classes are exactly the orientations used here:
`Manifold.OrientedManifold.exists_surjective_orientation` proves it with everything written out, and
`Manifold.OrientedManifold.existsUnique_homotopyClass` says it for oriented manifolds.

Convention: the manifold has the model `I`, so its dimension is that of the model vector space
and it has boundary or corners when the model allows them; for `I = 𝓡 n` these are the oriented
smooth manifolds of dimension `n` without boundary. The orientation of the tangent bundle is
given as a `Manifold.Orientation`: an orientation of each tangent space, locally constant when
read in charts.

See more: standard textbooks -/
structure OrientedManifold [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H) where
  /-- The set of points of the manifold. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  /-- The chosen orientation of the tangent bundle. -/
  orientation : Orientation I carrier

namespace OrientedManifold

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} (M : OrientedManifold I)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : SecondCountableTopology M.carrier := M.secondCountableTopology

instance : ChartedSpace H M.carrier := M.chartedSpace

instance : IsManifold I ∞ M.carrier := M.isManifold

end OrientedManifold

end Manifold
