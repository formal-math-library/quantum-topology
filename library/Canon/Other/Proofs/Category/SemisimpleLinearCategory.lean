import Canon.Other.Proofs.Category.Semisimple
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The bicategory of finite semisimple linear categories

Finite semisimple `k`-linear categories, `k`-linear functors and natural transformations form a
bicategory, the target of the linear representations of bordism bicategories.
-/

universe w v u

namespace Canon

open CategoryTheory Limits

variable (k : Type w) [Field k]

set_option linter.checkUnivs false in
/-- A finite semisimple `k`-linear category: a `k`-linear abelian category with finite-dimensional
spaces of morphisms, in which every object is a finite direct sum of simple objects and which has
only finitely many isomorphism classes of simple objects. These are the objects of the
bicategory of finite semisimple linear categories, which is also written `2Vect` or `LinCatss`.


-/
structure SemisimpleLinearCategory where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [isSemisimple : IsSemisimpleCategory carrier]
  finiteDimensional_hom : ∀ X Y : carrier, Module.Finite k (X ⟶ Y)
  finite_simpleClass : Finite (SimpleClass carrier)

namespace SemisimpleLinearCategory

variable {k}

instance : CoeSort (SemisimpleLinearCategory.{w, v, u} k) (Type u) := ⟨carrier⟩

instance (C : SemisimpleLinearCategory.{w, v, u} k) : Category.{v} C.carrier := C.category

instance (C : SemisimpleLinearCategory.{w, v, u} k) : Abelian C.carrier := C.abelian

instance (C : SemisimpleLinearCategory.{w, v, u} k) : Linear k C.carrier := C.linear

instance (C : SemisimpleLinearCategory.{w, v, u} k) : IsSemisimpleCategory C.carrier :=
  C.isSemisimple

instance (C : SemisimpleLinearCategory.{w, v, u} k) (X Y : C.carrier) :
    Module.Finite k (X ⟶ Y) :=
  C.finiteDimensional_hom X Y

instance (C : SemisimpleLinearCategory.{w, v, u} k) : Finite (SimpleClass C.carrier) :=
  C.finite_simpleClass

/-- A 1-morphism of finite semisimple linear categories: a `k`-linear functor.

-/
structure Hom (C D : SemisimpleLinearCategory.{w, v, u} k) where
  /-- The underlying functor. -/
  functor : C ⥤ D
  [additive : functor.Additive]
  [linear : functor.Linear k]

instance {C D : SemisimpleLinearCategory.{w, v, u} k} (F : Hom C D) : F.functor.Additive :=
  F.additive

instance {C D : SemisimpleLinearCategory.{w, v, u} k} (F : Hom C D) : F.functor.Linear k :=
  F.linear

instance : CategoryStruct (SemisimpleLinearCategory.{w, v, u} k) where
  Hom := Hom
  id C := { functor := 𝟭 C }
  comp S T := { functor := S.functor ⋙ T.functor }

/-- The 2-morphisms: natural transformations of the underlying functors, with vertical
composition.

-/
instance homCategory (C D : SemisimpleLinearCategory.{w, v, u} k) : Category (C ⟶ D) where
  Hom F G := F.functor ⟶ G.functor
  id F := 𝟙 F.functor
  comp η θ := η ≫ θ

@[ext]
lemma hom₂_ext {C D : SemisimpleLinearCategory.{w, v, u} k} {F G : C ⟶ D} {η θ : F ⟶ G}
    (h : ∀ X, η.app X = θ.app X) : η = θ :=
  NatTrans.ext (funext h)

@[simp]
lemma id_app {C D : SemisimpleLinearCategory.{w, v, u} k} (F : C ⟶ D) (X : C) :
    (𝟙 F : F ⟶ F).app X = 𝟙 (F.functor.obj X) :=
  rfl

@[simp]
lemma comp_app {C D : SemisimpleLinearCategory.{w, v, u} k} {F G H : C ⟶ D} (η : F ⟶ G)
    (θ : G ⟶ H) (X : C) : (η ≫ θ).app X = η.app X ≫ θ.app X :=
  rfl

@[simp]
lemma id_functor (C : SemisimpleLinearCategory.{w, v, u} k) : (𝟙 C : C ⟶ C).functor = 𝟭 C :=
  rfl

@[simp]
lemma comp_functor {C D E : SemisimpleLinearCategory.{w, v, u} k} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).functor = F.functor.comp G.functor :=
  rfl

/-- The bicategory of finite semisimple `k`-linear categories, `k`-linear functors and natural
transformations, with composition of functors and whiskering of natural transformations.

-/
instance bicategory : Bicategory (SemisimpleLinearCategory.{w, v, u} k) where
  homCategory C D := homCategory C D
  whiskerLeft K _ _ α := Functor.whiskerLeft K.functor α
  whiskerRight α K := Functor.whiskerRight α K.functor
  associator F G H :=
    { hom := (Functor.associator F.functor G.functor H.functor).hom
      inv := (Functor.associator F.functor G.functor H.functor).inv
      hom_inv_id := (Functor.associator F.functor G.functor H.functor).hom_inv_id
      inv_hom_id := (Functor.associator F.functor G.functor H.functor).inv_hom_id }
  leftUnitor F :=
    { hom := (Functor.leftUnitor F.functor).hom
      inv := (Functor.leftUnitor F.functor).inv
      hom_inv_id := (Functor.leftUnitor F.functor).hom_inv_id
      inv_hom_id := (Functor.leftUnitor F.functor).inv_hom_id }
  rightUnitor F :=
    { hom := (Functor.rightUnitor F.functor).hom
      inv := (Functor.rightUnitor F.functor).inv
      hom_inv_id := (Functor.rightUnitor F.functor).hom_inv_id
      inv_hom_id := (Functor.rightUnitor F.functor).inv_hom_id }
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight _ H := NatTrans.ext (funext fun _ => H.functor.map_id _)
  comp_whiskerRight _ _ H := NatTrans.ext (funext fun _ => H.functor.map_comp _ _)
  whisker_exchange η θ := NatTrans.ext (funext fun X => (θ.naturality (η.app X)).symm)
  id_whiskerLeft := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  comp_whiskerLeft := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  whiskerRight_id := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  whiskerRight_comp := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  whisker_assoc := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  pentagon := by intros; refine NatTrans.ext (funext fun _ => ?_); simp
  triangle := by intros; refine NatTrans.ext (funext fun _ => ?_); simp

end SemisimpleLinearCategory

end Canon
