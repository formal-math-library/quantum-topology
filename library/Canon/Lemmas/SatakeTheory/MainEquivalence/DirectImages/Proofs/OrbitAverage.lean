import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.PointImages

/-!
# Averages over orbits

Let a family of points of a prestack `Z` become constant on a smooth affine scheme of parameters,
like a family with an action of a reductive group on the orbit of a point. An average of the
functions on these parameters is a map of direct images.

## Main definition

* `SatakeTheory.MainEquivalence.OrbitAverage`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  (D : ∀ z : Z.points _⦋0⦌, DirectImage (pointSlice.toBase Z z))

/-- An *average over an orbit* of a point `s` of `Z`: a family of points that is constant with value
`s` on a smooth affine scheme of parameters, and an average of the functions on this scheme that
factors through a compact sheaf on the functions on the family. -/
structure OrbitAverage (s : Z.points _⦋0⦌) where
  /-- The family. -/
  family : DiscretePoint Z.proj
  /-- The parameters on which it is constant. -/
  orbit : DiscretePoint Z.proj
  finiteType : Algebra.FiniteType k family.R
  smooth : Algebra.Smooth k orbit.R
  /-- The restriction of the family. -/
  restriction : Edge family.pt orbit.pt
  /-- The constant family. -/
  constant : Edge s orbit.pt
  /-- The average of functions with values in sheaves. -/
  average : (D orbit.pt).sheaf ⟶ (D s).sheaf
  /-- The average of functions. -/
  integral : End (unitObject (pointSlice Z orbit.pt)) →ₗ[k] k
  integral_one : integral 1 = 1
  average_eq (a) :
    edgeRestrict D constant ≫ ((D orbit.pt).scalar a).asHom ≫ average = integral a • 𝟙 (D s).sheaf
  /-- The image of the average on the family. -/
  image : StableHomotopy (isStableCategory_qcoh Z)
  isCompact : factorsFiniteSums.{u} _ image
  /-- The average on the family. -/
  toImage : (D family.pt).sheaf ⟶ image
  /-- Its value at `s`. -/
  value : image ⟶ (D s).sheaf
  toImage_value : toImage ≫ value = edgeRestrict D restriction ≫ average

end SatakeTheory.MainEquivalence
