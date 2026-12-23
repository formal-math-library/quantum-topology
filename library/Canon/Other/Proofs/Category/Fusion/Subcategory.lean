import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Tensor subcategories and fusion subcategories

A tensor subcategory of an abelian rigid monoidal category is a full subcategory closed under
subquotients, direct sums, tensor products and duals. In a semisimple category subquotients are
direct summands, and the tensor subcategories of a fusion category are its fusion subcategories.
The full subcategory of a tensor subcategory is again abelian, rigid monoidal, linear, semisimple
or fusion, and it carries the restriction of a braiding.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory ObjectProperty
open scoped ZeroObject

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

/-- A tensor subcategory of an abelian rigid monoidal category with additive tensor product, such
as a multitensor, tensor or fusion category (then a fusion subcategory): a class of objects, taken
as a full subcategory, that contains the unit and is closed under finite direct sums, subobjects,
quotients, tensor products and both duals.


-/
@[ext]
structure TensorSubcategory (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] where
  /-- The objects of the subcategory. -/
  prop : ObjectProperty C
  /-- The unit object belongs to the subcategory. -/
  prop_unit : prop (𝟙_ C)
  /-- The subcategory is closed under tensor products. -/
  prop_tensor : ∀ X Y : C, prop X → prop Y → prop (X ⊗ Y)
  /-- The subcategory is closed under duals `Xᘁ`. -/
  prop_rightDual : ∀ X : C, prop X → prop Xᘁ
  /-- The subcategory is closed under duals `ᘁX`. -/
  prop_leftDual : ∀ X : C, prop X → prop (ᘁX)
  /-- The subcategory is closed under subobjects. -/
  isClosedUnderSubobjects : prop.IsClosedUnderSubobjects
  /-- The subcategory is closed under quotient objects. -/
  isClosedUnderQuotients : prop.IsClosedUnderQuotients
  /-- The subcategory is closed under finite direct sums. -/
  isClosedUnderFiniteProducts : prop.IsClosedUnderFiniteProducts

variable {C}

namespace TensorSubcategory

variable (S : TensorSubcategory C)

instance : PartialOrder (TensorSubcategory C) :=
  PartialOrder.lift TensorSubcategory.prop fun _ _ h => TensorSubcategory.ext h

theorem le_def {S T : TensorSubcategory C} : S ≤ T ↔ ∀ X, S.prop X → T.prop X :=
  Iff.rfl

instance : S.prop.IsMonoidal where
  prop_unit := S.prop_unit
  prop_tensor := S.prop_tensor

instance : S.prop.IsClosedUnderSubobjects :=
  S.isClosedUnderSubobjects

instance : S.prop.IsClosedUnderQuotients :=
  S.isClosedUnderQuotients

instance : S.prop.IsClosedUnderFiniteProducts :=
  S.isClosedUnderFiniteProducts

instance : S.prop.IsStableUnderRetracts where
  of_retract r h := S.prop.prop_of_mono r.i h

instance : S.prop.Nonempty :=
  nonempty_of_prop S.prop_unit

instance : S.prop.ContainsZero where
  exists_zero := ⟨0, isZero_zero C, S.prop.prop_of_mono (0 : (0 : C) ⟶ 𝟙_ C) S.prop_unit⟩

/-- The exact pairing in the subcategory given by one in the ambient category. -/
@[instance_reducible]
def exactPairing {X Y : S.prop.FullSubcategory} [ExactPairing X.obj Y.obj] :
    ExactPairing X Y where
  evaluation' := homMk (ε_ X.obj Y.obj)
  coevaluation' := homMk (η_ X.obj Y.obj)
  evaluation_coevaluation' := by
    ext; exact ExactPairing.evaluation_coevaluation X.obj Y.obj
  coevaluation_evaluation' := by
    ext; exact ExactPairing.coevaluation_evaluation X.obj Y.obj

instance : RigidCategory S.prop.FullSubcategory where
  rightDual X :=
    letI : ExactPairing X (⟨X.objᘁ, S.prop_rightDual _ X.property⟩ : S.prop.FullSubcategory) :=
      haveI : ExactPairing X.obj
          ((⟨X.objᘁ, S.prop_rightDual _ X.property⟩ : S.prop.FullSubcategory)).obj :=
        HasRightDual.exact
      S.exactPairing
    ⟨⟨X.objᘁ, S.prop_rightDual _ X.property⟩⟩
  leftDual X :=
    letI : ExactPairing (⟨ᘁX.obj, S.prop_leftDual _ X.property⟩ : S.prop.FullSubcategory) X :=
      haveI : ExactPairing
          ((⟨ᘁX.obj, S.prop_leftDual _ X.property⟩ : S.prop.FullSubcategory)).obj X.obj :=
        HasLeftDual.exact
      S.exactPairing
    ⟨⟨ᘁX.obj, S.prop_leftDual _ X.property⟩⟩

/-- An object of a tensor subcategory is simple in the subcategory exactly when it is simple in
the ambient category. -/
theorem simple_iff {X : S.prop.FullSubcategory} : Simple X ↔ Simple X.obj :=
  simple_fullSubcategory_iff S.prop

instance [IsSemisimpleCategory C] : IsSemisimpleCategory S.prop.FullSubcategory :=
  isSemisimpleCategory_fullSubcategory S.prop

theorem isFusionCategory (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    [IsFusionCategory k C] :
    IsFusionCategory k S.prop.FullSubcategory where
  finiteDimensional_hom := fun X Y => finite_hom_fullSubcategory S.prop k X Y
  finite_simpleClass :=
    haveI := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
    finite_simpleClass_fullSubcategory S.prop
  finrank_end_unit := by
    rw [← IsFusionCategory.finrank_end_unit (k := k) (C := C)]
    exact (InducedCategory.homLinearEquiv (R := k)).finrank_eq

omit [RigidCategory C] [MonoidalPreadditive C] [MonoidalCategory C] [Abelian C] in
theorem isClosedUnderFiniteProducts_top : (⊤ : ObjectProperty C).IsClosedUnderFiniteProducts :=
  ⟨fun _ _ => ⟨fun _ _ => trivial⟩⟩

variable (C) in
/-- The whole category as a tensor subcategory of itself. -/
instance : Top (TensorSubcategory C) where
  top :=
    { prop := ⊤
      prop_unit := trivial
      prop_tensor := fun _ _ _ _ => trivial
      prop_rightDual := fun _ _ => trivial
      prop_leftDual := fun _ _ => trivial
      isClosedUnderSubobjects := ⟨fun _ _ _ => trivial⟩
      isClosedUnderQuotients := ⟨fun _ _ _ => trivial⟩
      isClosedUnderFiniteProducts := isClosedUnderFiniteProducts_top }

/-- In a semisimple category a class of objects that is closed under direct summands, finite
direct sums, tensor products and duals and contains the unit is a tensor subcategory. -/
def ofRetracts [IsSemisimpleCategory C] (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts]
    (hr : ∀ X, P X → P Xᘁ) (hl : ∀ X, P X → P (ᘁX)) : TensorSubcategory C where
  prop := P
  prop_unit := P.prop_unit
  prop_tensor := fun _ _ => P.prop_tensor
  prop_rightDual := hr
  prop_leftDual := hl
  isClosedUnderSubobjects := ⟨fun f _ hY => P.prop_of_retract (exists_retract_of_mono f).choose hY⟩
  isClosedUnderQuotients := ⟨fun f _ hX => P.prop_of_retract (exists_retract_of_epi f).choose hX⟩
  isClosedUnderFiniteProducts := inferInstance

end TensorSubcategory

/-- A semisimple rigid monoidal category with additive tensor product, such as a fusion category,
is trivial if the unit object is simple and each simple object is isomorphic to it.


-/
def IsTrivialTensorCategory (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [IsSemisimpleCategory C] : Prop :=
  Simple (𝟙_ C) ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)

end Canon
