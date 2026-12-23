import Canon.CategoryTheory.Monoidal.Fusion.SphericalStructure
import Canon.TensorCat.Pivotal

/-!
# Dimensions in a pivotal category

The isomorphisms `X ≅ X**` of a pivotal category are a choice of isomorphisms to the double
duals, and such a choice gives each object two dimensions. The dimension of the pivotal category
is the second one; in a spherical category it is also the first one.
-/

namespace SharedLemmasB.PivotalDimension

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable (C) in
/-- The isomorphisms of a pivotal category to the double duals, without the compatibility with
the tensor product. -/
def doubleDualIso : DoubleDualIso C where
  iso := PivotalCategoryB.pivotalIso
  naturality := PivotalCategoryB.pivotalIso_naturality

/-- The dimension of an object of a pivotal category is its second dimension for the
isomorphisms to the double duals. -/
theorem dimMinus_doubleDualIso (X : C) :
    (doubleDualIso C).dimMinus X = PivotalCategoryB.dim X :=
  rfl

/-- In a spherical category it is the first dimension as well. -/
theorem dimPlus_doubleDualIso [IsSpherical C] (X : C) :
    (doubleDualIso C).dimPlus X = PivotalCategoryB.dim X :=
  (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm

end SharedLemmasB.PivotalDimension
