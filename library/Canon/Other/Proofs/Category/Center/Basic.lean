/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Center.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The Drinfeld centre

`Canon.DrinfeldCenter C` is Mathlib's `CategoryTheory.Center C` under a name of our own, so that
it can carry the additive, linear, rigid and pivotal structures that `C` induces on it.

## Main definitions

* `Canon.DrinfeldCenter C`: objects of `C` with a half-braiding, a braided monoidal category.
* `Canon.DrinfeldCenter.forget C`: the monoidal functor that drops the half-braiding.
* `Canon.DrinfeldCenter.ofBraided C`: a braided category inside its centre, by its braiding.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The Drinfeld centre (quantum double) of a monoidal category `C`: the objects are pairs
`(X, β)` of an object `X` of `C` and a half-braiding, a family of isomorphisms
`β U : X ⊗ U ≅ U ⊗ X`, natural in `U`, with `β (U ⊗ V)` the crossing past `U` followed by the
crossing past `V`; morphisms are morphisms of `C` commuting with the half-braidings.


-/
def DrinfeldCenter : Type max u v :=
  Center C

namespace DrinfeldCenter

noncomputable instance : Category.{v} (DrinfeldCenter C) :=
  (inferInstance : Category (Center C))

noncomputable instance : MonoidalCategory (DrinfeldCenter C) :=
  (inferInstance : MonoidalCategory (Center C))

/-- The braiding of the centre: `c((X, β), (Y, γ))` is `β Y : X ⊗ Y ≅ Y ⊗ X`, the component at
`Y` of the half-braiding of the left factor.


-/
noncomputable instance braidedCategory : BraidedCategory (DrinfeldCenter C) :=
  { (Center.braidedCategoryCenter : BraidedCategory (Center C)) with
    braiding := fun X Y => @Center.isoMk C _ _ (X ⊗ Y) (Y ⊗ X)
      ⟨(X.2.β Y.1 : X.1 ⊗ Y.1 ≅ Y.1 ⊗ X.1).hom, fun U => (Center.braiding X Y).hom.comm U⟩
      (inferInstanceAs (IsIso (X.2.β Y.1).hom)) }

/-- The functor from the centre to `C` that drops the half-braiding; it is monoidal. -/
noncomputable def forget : DrinfeldCenter C ⥤ C :=
  Center.forget C

noncomputable instance : (forget C).Monoidal :=
  (inferInstance : (Center.forget C).Monoidal)

instance : (forget C).ReflectsIsomorphisms :=
  inferInstanceAs (Center.forget C).ReflectsIsomorphisms

instance : (forget C).Faithful where
  map_injective h := Center.ext _ _ h

variable {C}

@[simp]
theorem forget_obj (X : DrinfeldCenter C) : (forget C).obj X = X.1 :=
  rfl

@[simp]
theorem forget_map {X Y : DrinfeldCenter C} (f : X ⟶ Y) : (forget C).map f = f.f :=
  rfl

@[ext]
theorem hom_ext {X Y : DrinfeldCenter C} {f g : X ⟶ Y} (h : f.f = g.f) : f = g :=
  Center.ext f g h

@[simp]
theorem id_f (X : DrinfeldCenter C) : (𝟙 X : X ⟶ X).f = 𝟙 X.1 :=
  rfl

@[simp]
theorem comp_f {X Y Z : DrinfeldCenter C} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f = f.f ≫ g.f :=
  rfl

@[simp]
theorem whiskerLeft_f (X : DrinfeldCenter C) {Y Z : DrinfeldCenter C} (f : Y ⟶ Z) :
    (X ◁ f).f = X.1 ◁ f.f :=
  rfl

@[simp]
theorem whiskerRight_f {Y Z : DrinfeldCenter C} (f : Y ⟶ Z) (X : DrinfeldCenter C) :
    (f ▷ X).f = f.f ▷ X.1 :=
  rfl

@[simp]
theorem tensor_fst (X Y : DrinfeldCenter C) : (X ⊗ Y).1 = X.1 ⊗ Y.1 :=
  rfl

@[simp]
theorem tensorUnit_fst : (𝟙_ (DrinfeldCenter C)).1 = 𝟙_ C :=
  rfl

@[simp]
theorem tensor_β (X Y : DrinfeldCenter C) (U : C) :
    (X ⊗ Y).2.β U = α_ _ _ _ ≪≫ whiskerLeftIso X.1 (Y.2.β U) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (X.2.β U) Y.1 ≪≫ α_ _ _ _ :=
  rfl

@[simp]
theorem tensorUnit_β (U : C) : (𝟙_ (DrinfeldCenter C)).2.β U = λ_ U ≪≫ (ρ_ U).symm :=
  rfl

@[simp]
theorem tensor_f {X Y Z W : DrinfeldCenter C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (f ⊗ₘ g).f = f.f ⊗ₘ g.f :=
  rfl

@[simp]
theorem associator_hom_f (X Y Z : DrinfeldCenter C) :
    (α_ X Y Z).hom.f = (α_ X.1 Y.1 Z.1).hom :=
  rfl

@[simp]
theorem associator_inv_f (X Y Z : DrinfeldCenter C) :
    (α_ X Y Z).inv.f = (α_ X.1 Y.1 Z.1).inv :=
  Center.associator_inv_f X Y Z

@[simp]
theorem leftUnitor_hom_f (X : DrinfeldCenter C) : (λ_ X).hom.f = (λ_ X.1).hom :=
  rfl

@[simp]
theorem leftUnitor_inv_f (X : DrinfeldCenter C) : (λ_ X).inv.f = (λ_ X.1).inv :=
  Center.leftUnitor_inv_f X

@[simp]
theorem rightUnitor_hom_f (X : DrinfeldCenter C) : (ρ_ X).hom.f = (ρ_ X.1).hom :=
  rfl

@[simp]
theorem rightUnitor_inv_f (X : DrinfeldCenter C) : (ρ_ X).inv.f = (ρ_ X.1).inv :=
  Center.rightUnitor_inv_f X

@[simp]
theorem braiding_hom_f (X Y : DrinfeldCenter C) : (β_ X Y).hom.f = (X.2.β Y.1).hom :=
  rfl

section OfBraided

variable (C) [BraidedCategory C]

/-- A braided category inside its centre: an object takes its braiding as half-braiding and a
morphism is sent to itself. It is monoidal with identity comparisons, and it is braided, full and
faithful.


-/
noncomputable def ofBraided : C ⥤ DrinfeldCenter C :=
  Center.ofBraided C

noncomputable instance : (ofBraided C).Monoidal :=
  inferInstanceAs (Center.ofBraided C).Monoidal

theorem ofBraided_map_braiding (X Y : C) :
    Functor.LaxMonoidal.μ (ofBraided C) X Y ≫ (ofBraided C).map (β_ X Y).hom =
      (β_ ((ofBraided C).obj X) ((ofBraided C).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ofBraided C) Y X :=
  hom_ext <| show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by simp

noncomputable instance : (ofBraided C).Braided where
  braided := ofBraided_map_braiding C

instance : (ofBraided C).Full where
  map_surjective f := ⟨f.f, hom_ext rfl⟩

instance : (ofBraided C).Faithful where
  map_injective h := congrArg (fun t => t.f) h

@[simp]
theorem ofBraided_obj_fst (X : C) : ((ofBraided C).obj X).1 = X :=
  rfl

@[simp]
theorem ofBraided_obj_β (X U : C) : ((ofBraided C).obj X).2.β U = β_ X U :=
  rfl

@[simp]
theorem ofBraided_map_f {X Y : C} (f : X ⟶ Y) : ((ofBraided C).map f).f = f :=
  rfl

end OfBraided

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : DrinfeldCenter C}

theorem add_crosses (f g : X ⟶ Y) (U : C) :
    (f.f + g.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (f.f + g.f) := by
  simp [f.comm U, g.comm U]

theorem neg_crosses (f : X ⟶ Y) (U : C) :
    (-f.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (-f.f) := by
  rw [show (-f.f) ▷ U = -(f.f ▷ U) from (tensorRight U).map_neg (f := f.f),
    show U ◁ (-f.f) = -(U ◁ f.f) from (tensorLeft U).map_neg (f := f.f),
    Preadditive.neg_comp, Preadditive.comp_neg, f.comm U]

theorem sub_crosses (f g : X ⟶ Y) (U : C) :
    (f.f - g.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (f.f - g.f) := by
  rw [show (f.f - g.f) ▷ U = f.f ▷ U - g.f ▷ U from (tensorRight U).map_sub,
    show U ◁ (f.f - g.f) = U ◁ f.f - U ◁ g.f from (tensorLeft U).map_sub,
    Preadditive.sub_comp, Preadditive.comp_sub, f.comm U, g.comm U]

theorem nsmul_crosses (n : ℕ) (f : X ⟶ Y) (U : C) :
    (n • f.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (n • f.f) := by
  rw [show (n • f.f) ▷ U = n • (f.f ▷ U) from (tensorRight U).map_nsmul (f := f.f) (n := n),
    show U ◁ (n • f.f) = n • (U ◁ f.f) from (tensorLeft U).map_nsmul (f := f.f) (n := n),
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, f.comm U]

theorem zsmul_crosses (n : ℤ) (f : X ⟶ Y) (U : C) :
    (n • f.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (n • f.f) := by
  rw [show (n • f.f) ▷ U = n • (f.f ▷ U) from (tensorRight U).map_zsmul (f := f.f) (r := n),
    show U ◁ (n • f.f) = n • (U ◁ f.f) from (tensorLeft U).map_zsmul (f := f.f) (r := n),
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, f.comm U]

instance : Zero (X ⟶ Y) := ⟨{ f := 0 }⟩
instance instAddHom : Add (X ⟶ Y) := ⟨fun f g => ⟨_, add_crosses f g⟩⟩
instance instNegHom : Neg (X ⟶ Y) := ⟨fun f => ⟨_, neg_crosses f⟩⟩
instance : Sub (X ⟶ Y) := ⟨fun f g => ⟨_, sub_crosses f g⟩⟩
instance : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨_, nsmul_crosses n f⟩⟩
instance : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨_, zsmul_crosses n f⟩⟩

@[simp]
theorem zero_f : (0 : X ⟶ Y).f = 0 :=
  rfl

@[simp]
theorem add_f (f g : X ⟶ Y) : (f + g).f = f.f + g.f :=
  rfl

@[simp]
theorem neg_f (f : X ⟶ Y) : (-f).f = -f.f :=
  rfl

@[simp]
theorem sub_f (f g : X ⟶ Y) : (f - g).f = f.f - g.f :=
  rfl

theorem f_injective : Function.Injective fun f : X ⟶ Y => f.f := fun _ _ h => hom_ext h

instance homAddCommGroup : AddCommGroup (X ⟶ Y) :=
  f_injective.addCommGroup _ rfl add_f
    neg_f (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The centre of a preadditive monoidal category with biadditive tensor product is preadditive:
the morphisms of the centre form a subgroup of the morphisms of `C`, so they are added, negated
and composed as in `C`.


-/
instance preadditive : Preadditive (DrinfeldCenter C) where
  homGroup _ _ := homAddCommGroup

instance : (forget C).Additive where

instance : MonoidalPreadditive (DrinfeldCenter C) :=
  monoidalPreadditive_of_faithful (forget C)

section Linear

variable {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]

theorem smul_crosses (r : k) (f : X ⟶ Y) (U : C) :
    (r • f.f) ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ (r • f.f) := by
  simp [f.comm U]

instance instSMulHom : SMul k (X ⟶ Y) :=
  ⟨fun r f => ⟨_, smul_crosses r f⟩⟩

@[simp]
theorem smul_f (r : k) (f : X ⟶ Y) : (r • f).f = r • f.f :=
  rfl

instance : Module k (X ⟶ Y) :=
  f_injective.module k ⟨⟨(·.f), rfl⟩, add_f⟩ fun _ _ => rfl

theorem smul_comp_eq (X Y Z : DrinfeldCenter C) (r : k) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (r • f) ≫ g = r • (f ≫ g) := by
  ext; simp

theorem comp_smul_eq (X Y Z : DrinfeldCenter C) (f : X ⟶ Y) (r : k) (g : Y ⟶ Z) :
    f ≫ (r • g) = r • (f ≫ g) := by
  ext; simp

/-- The centre of a linear monoidal category is linear: the morphisms of the centre form a
submodule of the morphisms of `C`, so they are added, scaled and composed as in `C`.


-/
instance linear : Linear k (DrinfeldCenter C) where
  smul_comp := smul_comp_eq
  comp_smul := comp_smul_eq

instance : (forget C).Linear k where

instance : MonoidalLinear k (DrinfeldCenter C) :=
  MonoidalLinear.ofFaithful k (forget C)

end Linear

end Preadditive

end DrinfeldCenter

end Canon
