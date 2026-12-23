import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation

/-!
# The oriented thickening of an oriented surface

An oriented manifold `F` is thickened to `F × (0, 1)`, oriented by that of `F` followed by the
upward direction.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port.Skein

/-- The interval of heights oriented upwards: the restriction of the standard orientation of the
real line. -/
def heightOrientation : ManifoldOrientation 𝓘(ℝ) openUnitInterval :=
  ManifoldOrientation.real.restrict openUnitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]

/-- The orientation of the thickening `F × (0, 1)` of an oriented manifold `F`: the orientation of
`F` followed by the upward vertical direction.

-/
def thickeningOrientation (o : ManifoldOrientation I F) :
    ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  o.prod heightOrientation

end Port.Skein
