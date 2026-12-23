/-
The Morita bicategory of finite-dimensional algebras.
-/
import Canon.Lemmas.Morita.BimoduleLinear
import Canon.Morita.Bicategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite-dimensional algebras and bimodules

Inside the Morita bicategory of algebras over a field the finite-dimensional algebras and the
bimodules of finite dimension form a sub-bicategory, with all maps of bimodules: the relative
tensor product of two finite-dimensional bimodules is a quotient of their tensor product over the
field.

## Main definitions

* `Morita.FinAlg k`: an object, a finite-dimensional algebra.
* `Morita.FinAlg.bicategory`: the bicategory structure.
* `Morita.FinAlg.unit k`, `Morita.FinAlg.RightMod A`: the algebra `k`, and the category of
  finite-dimensional right `A`-modules as that of bimodules from `k` to `A`.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

/-- A finite-dimensional algebra over the field `k`. With the bimodules of finite dimension over
`k` as 1-morphisms and all maps of bimodules as 2-morphisms these form the sub-bicategory
`Alg_k` of the Morita bicategory of algebras.

See more: bdsv-modular-categories-bordism p.57 -/
structure FinAlg (k : Type u) [Field k] where
  /-- The algebra. -/
  toAlg2 : Alg2.{u} k
  /-- The algebra has finite dimension. -/
  [finite : Module.Finite k toAlg2.carrier]

namespace FinAlg

variable {k : Type u} [Field k]

instance instFinite (A : FinAlg k) : Module.Finite k A.toAlg2.carrier :=
  A.finite

/-- The bimodules of finite dimension over the field. -/
def finiteDimensional (A B : FinAlg k) :
    ObjectProperty (BimoduleCat k A.toAlg2.carrier B.toAlg2.carrier) :=
  fun M => Module.Finite k M.carrier

/-- The 1-morphisms from `A` to `B`, the finite-dimensional bimodules. -/
abbrev Hom (A B : FinAlg k) : Type (u + 1) :=
  (finiteDimensional A B).FullSubcategory

/-- The relative tensor product of two finite-dimensional bimodules has finite dimension. -/
theorem finite_tensorObj {A B C : FinAlg k} (M : Hom A B) (N : Hom B C) :
    finiteDimensional A C (BimoduleCat.tensorObj M.obj N.obj) := by
  have hM : Module.Finite k M.obj.carrier := M.property
  have hN : Module.Finite k N.obj.carrier := N.property
  exact Module.Finite.of_surjective (Bimodule.balancing M.obj.str N.obj.str).mkQ
    (Submodule.mkQ_surjective _)

/-- Identities and composition: the algebra itself and the relative tensor product. -/
instance categoryStruct : CategoryStruct.{u + 1} (FinAlg k) where
  Hom := Hom
  id A := ⟨BimoduleCat.of (Bimodule.regular k A.toAlg2.carrier), A.finite⟩
  comp M N := ⟨BimoduleCat.tensorObj M.obj N.obj, finite_tensorObj M N⟩

/-- The maps of bimodules between two 1-morphisms. -/
instance homCategory (A B : FinAlg k) : Category.{u} (A ⟶ B) :=
  inferInstanceAs (Category (finiteDimensional A B).FullSubcategory)

/-- The bicategory `Alg_k` of finite-dimensional algebras, finite-dimensional bimodules and all
maps of bimodules, with the composition, identities, associators and unitors of the Morita
bicategory of algebras.

See more: bdsv-modular-categories-bordism p.57 -/
instance bicategory : Bicategory.{u, u + 1} (FinAlg k) where
  homCategory := homCategory
  whiskerLeft M _ _ f :=
    ObjectProperty.homMk (BimoduleCat.whiskerLeft M.obj f.hom)
  whiskerRight f N :=
    ObjectProperty.homMk (BimoduleCat.whiskerRight f.hom N.obj)
  associator M N P := ObjectProperty.isoMk _ (BimoduleCat.associator M.obj N.obj P.obj)
  leftUnitor M := ObjectProperty.isoMk _ (BimoduleCat.leftUnitor M.obj)
  rightUnitor M := ObjectProperty.isoMk _ (BimoduleCat.rightUnitor M.obj)
  whiskerLeft_id {A B C} M N :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) M.obj N.obj)
  whiskerLeft_comp {A B C} M {_ _ _} f g :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) M.obj f.hom g.hom)
  id_whiskerLeft {A B _ _} f :=
    ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) f.hom)
  comp_whiskerLeft {A B C D} M N {_ _} f :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) (d := D.toAlg2) M.obj N.obj f.hom)
  id_whiskerRight {A B C} M N :=
    ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) M.obj N.obj)
  comp_whiskerRight {A B C _ _ _} f g Q :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) f.hom g.hom Q.obj)
  whiskerRight_id {A B _ _} f :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) f.hom)
  whiskerRight_comp {A B C D _ _} f P Q :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) (d := D.toAlg2) f.hom P.obj Q.obj)
  whisker_assoc {A B C D} M {_ _} f Q :=
    ObjectProperty.hom_ext _ (Bicategory.whisker_assoc (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) (d := D.toAlg2) M.obj f.hom Q.obj)
  whisker_exchange {A B C _ _ _ _} f g :=
    ObjectProperty.hom_ext _ (Bicategory.whisker_exchange (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) f.hom g.hom)
  pentagon {A B C D E} M N P Q :=
    ObjectProperty.hom_ext _ (Bicategory.pentagon (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) (d := D.toAlg2) (e := E.toAlg2) M.obj N.obj P.obj Q.obj)
  triangle {A B C} M N :=
    ObjectProperty.hom_ext _ (Bicategory.triangle (B := Alg2 k) (a := A.toAlg2)
      (b := B.toAlg2) (c := C.toAlg2) M.obj N.obj)

variable (k) in
/-- The field as a finite-dimensional algebra over itself. -/
abbrev unit : FinAlg k :=
  ⟨Alg2.of k k⟩

/-- The category of finite-dimensional right modules over `A`, as that of finite-dimensional
bimodules from `k` to `A`: on a vector space there is only one left action of `k`. -/
abbrev RightMod (A : FinAlg k) : Type (u + 1) :=
  unit k ⟶ A

/-- The maps between two 1-morphisms form abelian groups and composition is biadditive. -/
instance homPreadditive (A B : FinAlg k) : Preadditive (A ⟶ B) :=
  inferInstanceAs (Preadditive (finiteDimensional A B).FullSubcategory)

/-- The maps between two 1-morphisms form vector spaces and composition is bilinear. -/
instance homLinear (A B : FinAlg k) : Linear k (A ⟶ B) :=
  inferInstanceAs (Linear k (finiteDimensional A B).FullSubcategory)

end FinAlg

end Morita
