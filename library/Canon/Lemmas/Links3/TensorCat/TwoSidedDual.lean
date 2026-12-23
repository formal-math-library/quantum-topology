/-
Two-sided duals in pivotal categories, for vector spaces and for graded lines.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Examples of two-sided duals

* `Published3.TwoSidedDual.ofDoubleDual e`: the right dual of an object with an isomorphism `e` onto
  its double dual, and `Published3.TwoSidedDual.ofPivotal X`: the right dual of an object of a
  pivotal category.
* `Published3.TwoSidedDual.ofLeftPivotal X`: the left dual of an object of a pivotal category with
  left duals.
* `Published3.TwoSidedDual.dualSpace K V`: the dual space of a finite-dimensional vector space.
* `Published3.TwoSidedDual.linesPivotal`: the rational lines graded by `ℤ`, as a pivotal category
  that is not spherical, and its object `Published3.TwoSidedDual.line` of degree `1`.
-/

namespace Published3.TwoSidedDual

open CategoryTheory MonoidalCategory TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right dual of an object with an isomorphism onto its double dual is a two-sided dual: the
isomorphism gives the second duality. -/
def ofDoubleDual [RightRigidCategory C] {X : C} (e : X ≅ ((Xᘁ : C)ᘁ : C)) :
    CategoryTheory.TwoSidedDual X where
  obj := (Xᘁ : C)
  leftPairing := exactPairingCongrRight e
  rightPairing := inferInstance

/-- In a pivotal category the right dual of an object is a two-sided dual: the second duality
comes from the pivotal isomorphism. -/
def ofPivotal [RightRigidCategory C] [PivotalCategoryB C] (X : C) : CategoryTheory.TwoSidedDual X :=
  ofDoubleDual (PivotalCategoryB.pivotalIso X)

/-- In a pivotal category with left duals the left dual of an object is a two-sided dual: the second
duality comes from the pivotal isomorphism. -/
def ofLeftPivotal [LeftRigidCategory C] [PivotalCategory C] (X : C) :
    CategoryTheory.TwoSidedDual X where
  obj := (ᘁX : C)
  leftPairing := inferInstance
  rightPairing := exactPairingCongrLeft (PivotalCategory.pivot X)

end General

/-- The dual space of a finite-dimensional vector space is a two-sided dual: the second duality
comes from the canonical isomorphism of the space with its double dual. -/
noncomputable def dualSpace (K : Type u) [Field K] (V : FGModuleCat.{u} K) :
    CategoryTheory.TwoSidedDual V :=
  ofDoubleDual (fgModuleCatDoubleDualIso K V)

/-- The pivotal structure of the character `n ↦ 2 ^ n` on the rational lines graded by `ℤ`. -/
@[instance_reducible]
def linesPivotal : PivotalCategoryB (Pointed (Pointed.trivialBicharacter ℚ ℤ)) :=
  Pointed.pivotalOfCharacter Pointed.twoPowCharacter Pointed.twoPowCharacter_add

/-- The rational line of degree `1`. -/
abbrev line : Pointed (Pointed.trivialBicharacter ℚ ℤ) := ⟨1⟩

/-- The two-sided dual of the rational line of degree `1` in the pivotal category of the character
`n ↦ 2 ^ n`. -/
def lineDual : CategoryTheory.TwoSidedDual line :=
  @ofPivotal _ _ _ _ linesPivotal line

end Published3.TwoSidedDual
