import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Linear presheaves with values in a linear category

The category of contravariant `k`-linear functors from one linear category to another stands in for
their tensor product. It has the zero object and the biproducts of the category of values, its
isomorphisms are those invertible at every argument, and a functor of values or of arguments acts
on it.

## Main definitions

* `Canon.LinearPresheaf`: the category of these functors.
* `Canon.LinearPresheaf.postFunctor`, `Canon.LinearPresheaf.preFunctor`: composition with a functor
  on the values and on the arguments.
-/

noncomputable section

open CategoryTheory Limits Opposite

namespace Canon

universe v₁ v₂ w₁ w₂ z

variable (k : Type z) [CommRing k] (C₂ : Type v₂) [Category.{w₂} C₂] [Preadditive C₂]
  [Linear k C₂] (C₁ : Type v₁) [Category.{w₁} C₁] [Preadditive C₁] [Linear k C₁]

/-- Contravariant functors that are additive and commute with scalars, with values in any linear
category. -/
def linearPresheafProperty : ObjectProperty (C₂ᵒᵖ ⥤ C₁) := fun M =>
  M.Additive ∧ ∀ ⦃X Y : C₂⦄ (f : X ⟶ Y) (r : k), M.map (r • f).op = r • M.map f.op

/-- The category of contravariant `k`-linear functors. -/
abbrev LinearPresheaf : Type _ := (linearPresheafProperty k C₂ C₁).FullSubcategory

namespace LinearPresheaf

variable {k C₂ C₁}

instance (M : LinearPresheaf k C₂ C₁) : M.obj.Additive := M.property.1

lemma map_op_smul (M : LinearPresheaf k C₂ C₁) {X Y : C₂} (f : X ⟶ Y) (r : k) :
    M.obj.map (r • f).op = r • M.obj.map f.op :=
  M.property.2 f r

lemma map_op_comp (M : LinearPresheaf k C₂ C₁) {X Y Z : C₂} (f : X ⟶ Y) (g : Y ⟶ Z) :
    M.obj.map g.op ≫ M.obj.map f.op = M.obj.map (f ≫ g).op :=
  (M.obj.map_comp _ _).symm

lemma map_op_sum (M : LinearPresheaf k C₂ C₁) {X Y : C₂} {α : Type*} (s : Finset α)
    (f : α → (X ⟶ Y)) : M.obj.map (∑ a ∈ s, f a).op = ∑ a ∈ s, M.obj.map (f a).op := by
  rw [← M.obj.map_sum]
  exact congrArg _ (map_sum (opHom X Y) f s)

lemma hom_ext {M N : LinearPresheaf k C₂ C₁} {f g : M ⟶ N}
    (h : ∀ X : C₂, f.hom.app (op X) = g.hom.app (op X)) : f = g :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun X => h X.unop))

variable (k C₂ C₁) in
/-- The value at an argument. -/
def eval (X : C₂) : LinearPresheaf k C₂ C₁ ⥤ C₁ :=
  (linearPresheafProperty k C₂ C₁).ι ⋙ (evaluation C₂ᵒᵖ C₁).obj (op X)

instance (X : C₂) : (eval k C₂ C₁ X).Additive where

instance (X : C₂) : (eval k C₂ C₁ X).Linear k where

lemma sum_app {M N : LinearPresheaf k C₂ C₁} {α : Type*} (s : Finset α) (f : α → (M ⟶ N))
    (X : C₂) : (∑ a ∈ s, f a).hom.app (op X) = ∑ a ∈ s, (f a).hom.app (op X) :=
  (eval k C₂ C₁ X).map_sum f s

/-- A map of linear presheaves is invertible if it is so at every argument. -/
lemma isIso_of_app {M N : LinearPresheaf k C₂ C₁} (f : M ⟶ N)
    (h : ∀ X : C₂, IsIso ((eval k C₂ C₁ X).map f)) : IsIso f := by
  have : ∀ X, IsIso (f.hom.app X) := fun X => h X.unop
  have : IsIso ((linearPresheafProperty k C₂ C₁).ι.map f) := NatIso.isIso_of_isIso_app f.hom
  exact isIso_of_reflects_iso f (linearPresheafProperty k C₂ C₁).ι

section zero

variable [HasZeroObject C₁]

open ZeroObject in
/-- The zero presheaf. -/
instance : HasZeroObject (LinearPresheaf k C₂ C₁) := by
  let Z : C₂ᵒᵖ ⥤ C₁ := (Functor.const _).obj 0
  have hZ : Z.Additive := ⟨fun {_ _ _ _} => (isZero_zero C₁).eq_of_src _ _⟩
  let O : LinearPresheaf k C₂ C₁ := ⟨Z, hZ, fun _ _ _ _ => (isZero_zero C₁).eq_of_src _ _⟩
  refine ⟨⟨O, fun M => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun M => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩⟩
  · exact hom_ext fun X => (isZero_zero C₁).eq_of_src _ _
  · exact hom_ext fun X => (isZero_zero C₁).eq_of_tgt _ _

end zero

section biproduct

variable [HasBinaryBiproducts C₁] (M N : LinearPresheaf k C₂ C₁)

/-- The bicone of the pointwise biproduct. -/
def bicone : BinaryBicone M N where
  pt := ⟨(pointwiseBinaryBicone M.obj N.obj).pt,
    ⟨fun {X Y f g} => (congrArg₂ biprod.map M.obj.map_add N.obj.map_add).trans
      (show biprod.map (M.obj.map f + M.obj.map g) (N.obj.map f + N.obj.map g) =
          biprod.map (M.obj.map f) (N.obj.map f) + biprod.map (M.obj.map g) (N.obj.map g) by
        apply biprod.hom_ext <;> simp)⟩,
    fun X Y f r => (congrArg₂ biprod.map (map_op_smul M f r) (map_op_smul N f r)).trans
      (show biprod.map (r • M.obj.map f.op) (r • N.obj.map f.op) =
          r • biprod.map (M.obj.map f.op) (N.obj.map f.op) by
        apply biprod.hom_ext <;> simp)⟩
  fst := ObjectProperty.homMk (pointwiseBinaryBicone M.obj N.obj).fst
  snd := ObjectProperty.homMk (pointwiseBinaryBicone M.obj N.obj).snd
  inl := ObjectProperty.homMk (pointwiseBinaryBicone M.obj N.obj).inl
  inr := ObjectProperty.homMk (pointwiseBinaryBicone M.obj N.obj).inr
  inl_fst := InducedCategory.hom_ext (pointwiseBinaryBicone M.obj N.obj).inl_fst
  inl_snd := InducedCategory.hom_ext (pointwiseBinaryBicone M.obj N.obj).inl_snd
  inr_fst := InducedCategory.hom_ext (pointwiseBinaryBicone M.obj N.obj).inr_fst
  inr_snd := InducedCategory.hom_ext (pointwiseBinaryBicone M.obj N.obj).inr_snd

instance : HasBinaryBiproducts (LinearPresheaf k C₂ C₁) where
  has_binary_biproduct M N := hasBinaryBiproduct_of_total (bicone M N)
    (hom_ext fun _ => biprod.total)

end biproduct

/-- Natural transformations of endofunctors from their components. -/
def natOfApp {U V : LinearPresheaf k C₂ C₁ ⥤ LinearPresheaf k C₂ C₁}
    (app : ∀ M X, (U.obj M).obj.obj (op X) ⟶ (V.obj M).obj.obj (op X))
    (h₁ : ∀ M {X Y : C₂} (f : X ⟶ Y),
      (U.obj M).obj.map f.op ≫ app M X = app M Y ≫ (V.obj M).obj.map f.op)
    (h₂ : ∀ {M N} (α : M ⟶ N) X,
      (U.map α).hom.app (op X) ≫ app N X = app M X ≫ (V.map α).hom.app (op X)) : U ⟶ V where
  app M := ObjectProperty.homMk
    { app := fun X => app M X.unop
      naturality := fun _ _ f => h₁ M f.unop }
  naturality _ _ α := hom_ext fun X => h₂ α X

section functors

variable (C₂) in
/-- Composition with a linear functor on the values. -/
def postFunctor (F : C₁ ⥤ C₁) [F.Additive] [F.Linear k] :
    LinearPresheaf k C₂ C₁ ⥤ LinearPresheaf k C₂ C₁ :=
  ObjectProperty.lift _ ((linearPresheafProperty k C₂ C₁).ι ⋙ (Functor.whiskeringRight _ _ _).obj F)
    fun M => ⟨inferInstanceAs (M.obj ⋙ F).Additive,
      fun X Y f r => by
        show F.map (M.obj.map (r • f).op) = r • F.map (M.obj.map f.op)
        rw [map_op_smul, F.map_smul]⟩

instance (F : C₁ ⥤ C₁) [F.Additive] [F.Linear k] :
    (postFunctor (k := k) C₂ F).Additive where
  map_add := hom_ext fun _ => F.map_add

instance (F : C₁ ⥤ C₁) [F.Additive] [F.Linear k] :
    (postFunctor (k := k) C₂ F).Linear k where
  map_smul _ r := hom_ext fun _ => F.map_smul r _

variable (C₁) in
/-- Composition with a linear functor on the arguments. -/
def preFunctor (F : C₂ ⥤ C₂) [F.Additive] [F.Linear k] :
    LinearPresheaf k C₂ C₁ ⥤ LinearPresheaf k C₂ C₁ :=
  ObjectProperty.lift _
    ((linearPresheafProperty k C₂ C₁).ι ⋙ (Functor.whiskeringLeft _ _ _).obj F.op)
    fun M => ⟨inferInstanceAs (F.op ⋙ M.obj).Additive,
      fun X Y f r => by
        show M.obj.map (F.map (r • f)).op = r • M.obj.map (F.map f).op
        rw [F.map_smul, map_op_smul]⟩

instance (F : C₂ ⥤ C₂) [F.Additive] [F.Linear k] :
    (preFunctor (k := k) C₁ F).Additive where
  map_add := hom_ext fun _ => rfl

instance (F : C₂ ⥤ C₂) [F.Additive] [F.Linear k] :
    (preFunctor (k := k) C₁ F).Linear k where
  map_smul _ _ := hom_ext fun _ => rfl

end functors

end LinearPresheaf

end Canon

end
