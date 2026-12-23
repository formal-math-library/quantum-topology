import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tensor, multifusion and fusion categories

Finiteness conditions on linear abelian categories and the resulting classes of tensor
categories. The structures (`Abelian`, `Linear`, `MonoidalCategory`, `RigidCategory`) are Mathlib's
and are passed as instances; the classes here are propositions about them. In `RigidCategory`,
`Xᘁ` is the dual `X*` with evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`, which is called the left dual in the book of
Etingof, Gelaki, Nikshych and Ostrik.
-/

universe w v u

namespace Canon

open CategoryTheory Limits MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]

/-- A `k`-linear abelian category is locally finite if its spaces of morphisms are finite
dimensional and all its objects have finite length.


-/
class IsLocallyFinite : Prop where
  finiteDimensional_hom : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  hasFiniteLength : ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X

/-- A `k`-linear abelian category is finite if it is locally finite, has enough projective
objects and has only finitely many isomorphism classes of simple objects.


-/
class IsFiniteCategory : Prop extends IsLocallyFinite k C where
  enoughProjectives : EnoughProjectives C
  finite_simpleClass : Finite (SimpleClass C)

instance [IsLocallyFinite k C] (X Y : C) : Module.Finite k (X ⟶ Y) :=
  IsLocallyFinite.finiteDimensional_hom X Y

/-- A multitensor category: a locally finite `k`-linear abelian rigid monoidal category whose
tensor product is bilinear on morphisms.

-/
class IsMultitensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    Prop extends IsLocallyFinite k C

/-- A tensor category: a multitensor category in which the endomorphisms of the unit object are
the scalars.

-/
class IsTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    Prop extends IsMultitensorCategory k C where
  finrank_end_unit : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1

/-- A finite tensor category: a tensor category whose underlying linear category is finite.

-/
class IsFiniteTensorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    Prop extends IsTensorCategory k C, IsFiniteCategory k C

/-- A multifusion category: a `k`-linear abelian rigid monoidal category with bilinear tensor
product which is semisimple, has finite-dimensional spaces of morphisms and has finitely many
isomorphism classes of simple objects.


-/
class IsMultifusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    Prop extends IsSemisimpleCategory C where
  finiteDimensional_hom : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  finite_simpleClass : Finite (SimpleClass C)

/-- A fusion category: a multifusion category in which the endomorphisms of the unit object are
the scalars.

-/
class IsFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
    Prop extends IsMultifusionCategory k C where
  finrank_end_unit : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1

instance [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsMultifusionCategory k C] (X Y : C) : Module.Finite k (X ⟶ Y) :=
  IsMultifusionCategory.finiteDimensional_hom X Y

/-- An object of a monoidal category is invertible if it has a two-sided inverse for the tensor
product, up to isomorphism.


-/
def IsInvertibleObject {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

/-- A category is pointed if each of its simple objects is invertible.

-/
def IsPointed (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C] : Prop :=
  ∀ X : C, Simple X → IsInvertibleObject X

/-- A fusion category over `k`, bundled with all of its structure.

-/
structure FusionCat where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isFusionCategory : IsFusionCategory k carrier]

instance (S : FusionCat.{w, v, u} k) : Category.{v} S.carrier :=
  S.category

instance (S : FusionCat.{w, v, u} k) : Abelian S.carrier :=
  S.abelian

instance (S : FusionCat.{w, v, u} k) : Linear k S.carrier :=
  S.linear

instance (S : FusionCat.{w, v, u} k) : MonoidalCategory S.carrier :=
  S.monoidal

instance (S : FusionCat.{w, v, u} k) : MonoidalPreadditive S.carrier :=
  S.monoidalPreadditive

instance (S : FusionCat.{w, v, u} k) : MonoidalLinear k S.carrier :=
  S.monoidalLinear

instance (S : FusionCat.{w, v, u} k) : RigidCategory S.carrier :=
  S.rigid

instance (S : FusionCat.{w, v, u} k) : IsFusionCategory k S.carrier :=
  S.isFusionCategory

/-- A multifusion category over `k`, bundled with all of its structure.

-/
structure MultifusionCat where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isMultifusionCategory : IsMultifusionCategory k carrier]

instance (S : MultifusionCat.{w, v, u} k) : Category.{v} S.carrier :=
  S.category

instance (S : MultifusionCat.{w, v, u} k) : Abelian S.carrier :=
  S.abelian

instance (S : MultifusionCat.{w, v, u} k) : Linear k S.carrier :=
  S.linear

instance (S : MultifusionCat.{w, v, u} k) : MonoidalCategory S.carrier :=
  S.monoidal

instance (S : MultifusionCat.{w, v, u} k) : MonoidalPreadditive S.carrier :=
  S.monoidalPreadditive

instance (S : MultifusionCat.{w, v, u} k) : MonoidalLinear k S.carrier :=
  S.monoidalLinear

instance (S : MultifusionCat.{w, v, u} k) : RigidCategory S.carrier :=
  S.rigid

instance (S : MultifusionCat.{w, v, u} k) : IsMultifusionCategory k S.carrier :=
  S.isMultifusionCategory

end Canon
