import Canon.Other.Proofs.HigherCategory.TensorMorita.Separable
import Canon.Published3.TensorCat.SeparableModule

/-!
# Separable left module categories in the Morita theory of tensor categories

The proofs about dualizable tensor categories have their own right modules over an algebra object,
separable algebra objects and separable left module categories. Over a linear monoidal category
they are those of the library: the two categories of right modules are isomorphic, with the same
action of the monoidal category.

## Main results

* `Published3.Links.SeparableModule.isSeparableAlgebraObject_iff`: the separable algebra objects
  are the same.
* `Published3.Links.SeparableModule.equiv`: the two categories of right modules are isomorphic.
* `Published3.Links.SeparableModule.isSeparableLeftModuleCategory_iff`: the separable left module
  categories are the same.
-/

universe w v u

namespace Published3.Links.SeparableModule

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The separable algebra objects of the proofs are those of the library. -/
theorem isSeparableAlgebraObject_iff (A : C) [MonObj A] :
    Canon.IsSeparableAlgebraObject A ↔ TensorCat.IsSeparableAlgebra A :=
  exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

variable (A : C) [MonObj A]

/-- A right module of the proofs as a right module of the library. -/
@[simps]
def toRightMod : Canon.RightModule A ⥤ TensorCat.RightMod A where
  obj M := ⟨M.X, M.act, M.act_one, by rw [← M.act_mul, Iso.inv_hom_id_assoc]⟩
  map f := ⟨f.hom, f.act_hom⟩

/-- A right module of the library as a right module of the proofs. -/
@[simps]
def ofRightMod : TensorCat.RightMod A ⥤ Canon.RightModule A where
  obj M := ⟨M.X, M.act, M.act_one, by rw [M.act_mul, Iso.hom_inv_id_assoc]⟩
  map f := ⟨f.1, f.2⟩

/-- The right modules of the proofs and those of the library form isomorphic categories. -/
def equiv : Canon.RightModule A ≌ TensorCat.RightMod A where
  functor := toRightMod A
  inverse := ofRightMod A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := TensorCat.RightMod.hom_ext (Category.comp_id (𝟙 X.X))

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]

variable {A} in
/-- A module functor to the right modules of the proofs is one to those of the library. -/
@[instance_reducible]
def leftLinearTo (F : M ⥤ Canon.RightModule A) [F.LeftLinear C] :
    (F ⋙ toRightMod A).LeftLinear C where
  μₗ c m := (toRightMod A).map (μₗ F c m)
  δₗ c m := (toRightMod A).map (δₗ F c m)
  μₗ_naturality_left f m := congrArg (toRightMod A).map (μₗ_naturality_left F f m)
  μₗ_naturality_right c _ _ f := congrArg (toRightMod A).map (μₗ_naturality_right F c f)
  μₗ_associativity c c' m := congrArg (toRightMod A).map (μₗ_associativity F c c' m)
  μₗ_unitality m := congrArg (toRightMod A).map (μₗ_unitality (C := C) F m)
  δₗ_naturality_left f m := congrArg (toRightMod A).map (δₗ_naturality_left F f m)
  δₗ_naturality_right c _ _ f := congrArg (toRightMod A).map (δₗ_naturality_right F c f)
  δₗ_associativity c c' m := congrArg (toRightMod A).map (δₗ_associativity F c c' m)
  δₗ_unitality_inv m := congrArg (toRightMod A).map (δₗ_unitality_inv (C := C) F m)
  μₗ_comp_δₗ c m := congrArg (toRightMod A).map (μₗ_comp_δₗ F c m)
  δₗ_comp_μₗ c m := congrArg (toRightMod A).map (δₗ_comp_μₗ F c m)

variable {A} in
/-- A module functor to the right modules of the library is one to those of the proofs. -/
@[instance_reducible]
def leftLinearOf (F : M ⥤ TensorCat.RightMod A) [F.LeftLinear C] :
    (F ⋙ ofRightMod A).LeftLinear C where
  μₗ c m := (ofRightMod A).map (μₗ F c m)
  δₗ c m := (ofRightMod A).map (δₗ F c m)
  μₗ_naturality_left f m := congrArg (ofRightMod A).map (μₗ_naturality_left F f m)
  μₗ_naturality_right c _ _ f := congrArg (ofRightMod A).map (μₗ_naturality_right F c f)
  μₗ_associativity c c' m := congrArg (ofRightMod A).map (μₗ_associativity F c c' m)
  μₗ_unitality m := congrArg (ofRightMod A).map (μₗ_unitality (C := C) F m)
  δₗ_naturality_left f m := congrArg (ofRightMod A).map (δₗ_naturality_left F f m)
  δₗ_naturality_right c _ _ f := congrArg (ofRightMod A).map (δₗ_naturality_right F c f)
  δₗ_associativity c c' m := congrArg (ofRightMod A).map (δₗ_associativity F c c' m)
  δₗ_unitality_inv m := congrArg (ofRightMod A).map (δₗ_unitality_inv (C := C) F m)
  μₗ_comp_δₗ c m := congrArg (ofRightMod A).map (μₗ_comp_δₗ F c m)
  δₗ_comp_μₗ c m := congrArg (ofRightMod A).map (δₗ_comp_μₗ F c m)

/-- The separable left module categories of the proofs are those of the library, over a linear
monoidal category. -/
theorem isSeparableLeftModuleCategory_iff (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] :
    Canon.IsSeparableLeftModuleCategory k C M ↔ IsSeparableLeftModuleCategory k C M := by
  constructor
  · rintro ⟨A, _, hA, e, _, hadd, hlin⟩
    refine ⟨⟨A⟩, (isSeparableAlgebraObject_iff A).1 hA, e.functor ⋙ toRightMod A,
      leftLinearTo e.functor, ?_, ?_, (e.trans (equiv A)).isEquivalence_functor⟩
    · exact ⟨fun {_ _ f g} => TensorCat.RightMod.hom_ext (hadd.map_add (f := f) (g := g))⟩
    · exact ⟨fun f r => TensorCat.RightMod.hom_ext (hlin.map_smul f r)⟩
  · rintro ⟨A, hA, F, _, hadd, hlin, _⟩
    refine ⟨A.X, A.mon, (isSeparableAlgebraObject_iff A.X).2 hA,
      F.asEquivalence.trans (equiv A.X).symm, leftLinearOf F, ?_, ?_⟩
    · exact ⟨fun {_ _ f g} => congrArg Subtype.val (hadd.map_add (f := f) (g := g))⟩
    · exact ⟨fun f r => congrArg Subtype.val (hlin.map_smul f r)⟩

end Published3.Links.SeparableModule
