/-
Frobenius objects in monoidal categories and Frobenius algebras.
-/
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Frobenius algebras

An object of a monoidal category with a monoid and a comonoid structure is Frobenius if
multiplication and comultiplication satisfy the two Frobenius equations. Frobenius algebras over a
commutative ring are such objects in the category of modules; their morphisms respect both
structures.

## Main definitions

* `IsFrobeniusObj X`: the two Frobenius equations for a monoid and comonoid structure on `X`.
* `IsFrobeniusHom f`: `f` respects both structures.
* `FrobeniusAlgebra k`: the category of Frobenius algebras over `k`.
* `CommFrobeniusAlgebra k`: its full subcategory of algebras with commutative multiplication.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid and comonoid structure on one object are Frobenius if comultiplying a product agrees
with comultiplying either one of the two factors and then multiplying its neighbouring leg with
the other factor. Associators of the monoidal category are inserted where they are needed.



-/
class IsFrobeniusObj (X : C) [MonObj X] [ComonObj X] : Prop where
  /-- Comultiply the right factor, then multiply its first leg by the left factor. -/
  comul_right_mul (X) : X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X = μ[X] ≫ Δ[X]
  /-- Comultiply the left factor, then multiply its second leg by the right factor. -/
  comul_left_mul (X) : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] = μ[X] ≫ Δ[X]

/-- A morphism between objects with monoid and comonoid structures respects both: it is a
morphism of monoids and a morphism of comonoids.



-/
class IsFrobeniusHom {X Y : C} [MonObj X] [ComonObj X] [MonObj Y] [ComonObj Y]
    (f : X ⟶ Y) : Prop extends IsMonHom f, IsComonHom f

instance {X : C} [MonObj X] [ComonObj X] : IsFrobeniusHom (𝟙 X) where

instance {X Y Z : C} [MonObj X] [ComonObj X] [MonObj Y] [ComonObj Y] [MonObj Z] [ComonObj Z]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsFrobeniusHom f] [IsFrobeniusHom g] : IsFrobeniusHom (f ≫ g) where

/-- A Frobenius algebra over a commutative ring `k`: a `k`-module with an associative unital
multiplication and a coassociative counital comultiplication, both `k`-linear, subject to the two
Frobenius equations.



-/
structure FrobeniusAlgebra (k : Type u) [CommRing k] where
  /-- The underlying module. -/
  X : ModuleCat.{u} k
  [mon : MonObj X]
  [comon : ComonObj X]
  [isFrobenius : IsFrobeniusObj X]

namespace FrobeniusAlgebra

variable {k : Type u} [CommRing k]

instance (A : FrobeniusAlgebra k) : MonObj A.X := A.mon

instance (A : FrobeniusAlgebra k) : ComonObj A.X := A.comon

/-- A morphism of Frobenius algebras: a linear map which is at once a morphism of algebras and a
morphism of coalgebras.

-/
@[ext]
structure Hom (A B : FrobeniusAlgebra k) where
  /-- The underlying linear map. -/
  hom : A.X ⟶ B.X
  [isFrobeniusHom_hom : IsFrobeniusHom hom]

/-- Frobenius algebras and their morphisms, composed as linear maps. -/
instance : Category (FrobeniusAlgebra k) where
  Hom A B := Hom A B
  id A := { hom := 𝟙 A.X }
  comp f g :=
    { hom := f.hom ≫ g.hom
      isFrobeniusHom_hom :=
        have := f.isFrobeniusHom_hom
        have := g.isFrobeniusHom_hom
        inferInstance }

@[ext]
lemma hom_ext {A B : FrobeniusAlgebra k} {f g : A ⟶ B} (w : f.hom = g.hom) : f = g := Hom.ext w

@[simp]
lemma id_hom (A : FrobeniusAlgebra k) : (𝟙 A : A ⟶ A).hom = 𝟙 A.X := rfl

@[simp]
lemma comp_hom {A B D : FrobeniusAlgebra k} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- A Frobenius algebra is commutative if its multiplication is unchanged by exchanging the two
factors.

-/
def IsCommutative : ObjectProperty (FrobeniusAlgebra k) := fun A => IsCommMonObj A.X

end FrobeniusAlgebra

/-- The category of commutative Frobenius algebras over a commutative ring `k`: the full
subcategory of Frobenius algebras whose product of two elements does not depend on their order.



-/
abbrev CommFrobeniusAlgebra (k : Type u) [CommRing k] :=
  (FrobeniusAlgebra.IsCommutative (k := k)).FullSubcategory

/-- The Frobenius algebra underlying a commutative one. -/
abbrev CommFrobeniusAlgebra.toFrobeniusAlgebra {k : Type u} [CommRing k]
    (A : CommFrobeniusAlgebra k) : FrobeniusAlgebra k := A.obj

end Canon
