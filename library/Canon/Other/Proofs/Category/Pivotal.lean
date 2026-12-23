import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Pivotal categories, quantum traces and spherical structures

In a right rigid monoidal category `Xᘁ` is Mathlib's right dual of `X`: it comes with
`η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`. This is the object that
Etingof–Gelaki–Nikshych–Ostrik write `X*` and call the left dual, so `Xᘁᘁ` is their `X**`.

We define the two quantum traces, pivotal structures, the two traces and the dimension that a
pivotal structure gives, sphericity, and negligible morphisms.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism `X ≅ Y` induces an isomorphism `Yᘁ ≅ Xᘁ` of right duals. -/
def rightDualMapIso {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := e.homᘁ
  inv := e.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

variable [RightRigidCategory C]

/-- The canonical isomorphism between the double dual of a tensor product and the tensor product
of the double duals, which makes the double dual a monoidal functor. -/
def doubleDualTensorIso (X Y : C) : ((X ⊗ Y)ᘁ)ᘁ ≅ (Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ :=
  (rightDualMapIso (rightDualTensorIso X Y)).symm ≪≫ rightDualTensorIso (Yᘁ) (Xᘁ)

/-- The left quantum trace of a morphism `a : X ⟶ Xᘁᘁ`: create the pair `X`, `Xᘁ`, apply `a` to
`X`, and close up with the evaluation of `Xᘁ`.

-/
def leftQuantumTrace {X : C} (a : X ⟶ (Xᘁ)ᘁ) : End (𝟙_ C) :=
  η_ X Xᘁ ≫ a ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

/-- The right quantum trace of a morphism `b : Xᘁᘁ ⟶ X`: create the pair `Xᘁ`, `Xᘁᘁ`, apply
`b` to `Xᘁᘁ`, and close up with the evaluation of `X`.


-/
def rightQuantumTrace {X : C} (b : (Xᘁ)ᘁ ⟶ X) : End (𝟙_ C) :=
  η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ b ≫ ε_ X Xᘁ

variable (C) in
/-- A pivotal structure on a rigid monoidal category: isomorphisms from each object to its double
dual which are natural and monoidal.


-/
class PivotalCategory where
  /-- The pivotal isomorphism at an object. -/
  pivotalIso : ∀ X : C, X ≅ (Xᘁ)ᘁ
  /-- The pivotal isomorphisms are natural. -/
  pivotalIso_naturality : ∀ {X Y : C} (f : X ⟶ Y),
    f ≫ (pivotalIso Y).hom = (pivotalIso X).hom ≫ (fᘁ)ᘁ
  /-- The pivotal isomorphisms are monoidal. -/
  pivotalIso_tensor : ∀ X Y : C,
    (pivotalIso (X ⊗ Y)).hom ≫ (doubleDualTensorIso X Y).hom =
      (pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom

open PivotalCategory (pivotalIso)

attribute [reassoc] PivotalCategory.pivotalIso_naturality PivotalCategory.pivotalIso_tensor

variable [PivotalCategory C]

/-- The trace of an endomorphism in a pivotal category: the left quantum trace of its composite
with the pivotal isomorphism.

-/
def catTrace {X : C} (f : X ⟶ X) : End (𝟙_ C) :=
  leftQuantumTrace (f ≫ (pivotalIso X).hom)

/-- The right trace of an endomorphism in a pivotal category: the right quantum trace of its
composite with the inverse of the pivotal isomorphism.

-/
def rightCatTrace {X : C} (f : X ⟶ X) : End (𝟙_ C) :=
  rightQuantumTrace ((pivotalIso X).inv ≫ f)

/-- The dimension of an object of a pivotal category: the left quantum trace of the pivotal
isomorphism.

-/
noncomputable def catDim (X : C) : End (𝟙_ C) :=
  leftQuantumTrace (pivotalIso X).hom

variable (C) in
/-- A pivotal category is spherical if the left trace and the right trace of every endomorphism
agree.


-/
class IsSpherical : Prop where
  /-- The two traces agree. -/
  trace_eq : ∀ {X : C} (f : X ⟶ X), catTrace f = rightCatTrace f

/-- A morphism `f : X ⟶ Y` of a pivotal category is negligible if its composite with every
morphism `Y ⟶ X` has trace zero.


-/
def IsNegligible [Preadditive C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, catTrace (g ≫ f) = 0

end Canon
