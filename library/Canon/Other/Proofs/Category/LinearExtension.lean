import Mathlib.Algebra.Category.ModuleCat.Adjunctions

/-!
# The linear extension of a category

For a commutative ring `R`, Mathlib's `Free R C` has as morphisms the finite formal
`R`-combinations of morphisms of `C`. We put this category on a wrapper of `C`, to which monoidal
structures can be attached.
-/

open CategoryTheory

namespace Canon

universe v u r

/-- An object of the `R`-linear extension (free linearisation) of `C`: an object of `C`. The
morphisms, the finite formal `R`-combinations of morphisms of `C`, and their bilinear composition
are given by `LinearExtension.category`.


-/
@[ext]
structure LinearExtension (R : Type r) (C : Type u) : Type u where
  /-- The object of `C`. -/
  obj : C

namespace LinearExtension

noncomputable section

variable (R : Type r) [CommRing R] {C : Type u} [Category.{v} C]

/-- The linear extension of the category `C`: a morphism is a finite formal `R`-linear
combination of morphisms of `C`, the identity is that of `C` with coefficient one and composition
is bilinear, extending that of `C`.


-/
instance category : Category (LinearExtension R C) where
  Hom X Y := (X.obj ⟶ Y.obj) →₀ R
  id X := Finsupp.single (𝟙 X.obj) 1
  comp {X Y Z} f g :=
    CategoryStruct.comp (obj := Free R C) (X := X.obj) (Y := Y.obj) (Z := Z.obj) f g
  id_comp {X Y} f := Category.id_comp (obj := Free R C) (X := X.obj) (Y := Y.obj) f
  comp_id {X Y} f := Category.comp_id (obj := Free R C) (X := X.obj) (Y := Y.obj) f
  assoc {W X Y Z} f g h := Category.assoc (obj := Free R C) (W := W.obj) (X := X.obj)
    (Y := Y.obj) (Z := Z.obj) f g h

end

end LinearExtension

end Canon
