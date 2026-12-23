/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Preadditive/Biproducts.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
/-
Finite length and semisimplicity are invariant under equivalences of categories.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Equivalences of categories preserve finite length and semisimplicity

For a functor `F : C ⥤ D` that is an equivalence of categories with zero morphisms:

* `TensorCat.HasFiniteLength.of_map_iso`: if `X` has finite length then so does every
  object isomorphic to `F X`;
* `TensorCat.IsSemisimpleObject.of_map_iso`;
* `TensorCat.IsSemisimple.of_isEquivalence`, `TensorCat.isSemisimple_congr`.

The identity functor gives the invariance of the two properties of objects under
isomorphism.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]

/-- A cokernel stays a cokernel when its middle object is replaced by an isomorphic one. -/
theorem nonempty_isColimit_cokernelCofork_of_iso {X Y Y' Z : C} {i : X ⟶ Y} {p : Y ⟶ Z}
    {w : i ≫ p = 0} (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (e : Y ≅ Y')
    (w' : (i ≫ e.hom) ≫ e.inv ≫ p = 0) :
    Nonempty (IsColimit (CokernelCofork.ofπ (e.inv ≫ p) w')) := by
  obtain ⟨hc⟩ := hp
  have key : ∀ {W : C} (g : Y' ⟶ W), (i ≫ e.hom) ≫ g = 0 → i ≫ e.hom ≫ g = 0 :=
    fun g hg => by rw [← Category.assoc]; exact hg
  refine ⟨CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg))) ?_ ?_⟩
  · intro W g hg
    have h1 : p ≫ hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) = e.hom ≫ g :=
      hc.fac (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) WalkingParallelPair.one
    rw [Category.assoc, h1, e.inv_hom_id_assoc]
  · intro W g hg m hm
    refine Cofork.IsColimit.hom_ext hc ?_
    have h1 : p ≫ hc.desc (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) = e.hom ≫ g :=
      hc.fac (CokernelCofork.ofπ (e.hom ≫ g) (key g hg)) WalkingParallelPair.one
    change p ≫ m = p ≫ _
    rw [h1, ← hm, Category.assoc, e.hom_inv_id_assoc]

/-- An equivalence of categories maps objects of finite length to objects of finite length,
and so does every object isomorphic to such an image. With the identity functor this says
that finite length is invariant under isomorphism. -/
theorem HasFiniteLength.of_map_iso (F : C ⥤ D) [F.IsEquivalence] {X : C}
    (h : HasFiniteLength X) {Y : D} (e : F.obj X ≅ Y) : HasFiniteLength Y := by
  induction h generalizing Y with
  | zero X hX => exact HasFiniteLength.zero Y ((F.map_isZero hX).of_iso e.symm)
  | @step X' X Z i p w hi hp hX' hZ ih =>
    have := hi
    have := hZ
    have w' : (F.map i ≫ e.hom) ≫ e.inv ≫ F.map p = 0 := by
      rw [Category.assoc, e.hom_inv_id_assoc, ← F.map_comp, w, F.map_zero]
    obtain ⟨hc⟩ := hp
    have hc' : Nonempty (IsColimit (CokernelCofork.ofπ (F.map p)
        ((CokernelCofork.ofπ p w).map_condition F))) :=
      ⟨(CokernelCofork.ofπ p w).mapIsColimit hc F⟩
    exact HasFiniteLength.step (F.map i ≫ e.hom) (e.inv ≫ F.map p) w' inferInstance
      (nonempty_isColimit_cokernelCofork_of_iso hc' e w') (ih (Iso.refl _)) (simple_obj F Z)

/-- An equivalence of categories maps objects of finite length to objects of finite
length. -/
theorem HasFiniteLength.map_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] {X : C}
    (h : HasFiniteLength X) : HasFiniteLength (F.obj X) :=
  h.of_map_iso F (Iso.refl _)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- An equivalence of categories with zero morphisms carries a biproduct bicone to a biproduct
bicone, since it preserves limits and colimits. -/
theorem nonempty_mapBicone_isBilimit {J : Type*} {S : J → C} (F : C ⥤ D) [F.IsEquivalence]
    {b : Bicone S} (hb : b.IsBilimit) : Nonempty (F.mapBicone b).IsBilimit :=
  ⟨{  isLimit :=
        IsLimit.ofIsoLimit
          ((IsLimit.postcomposeHomEquiv (Discrete.compNatIsoDiscrete _ _)
            (F.mapCone b.toCone)).symm (isLimitOfPreserves F hb.isLimit)) <|
          Cone.ext (Iso.refl _) (by rintro ⟨⟩; simp)
      isColimit :=
        IsColimit.ofIsoColimit
          ((IsColimit.precomposeInvEquiv (Discrete.compNatIsoDiscrete _ _)
            (F.mapCocone b.toCocone)).symm (isColimitOfPreserves F hb.isColimit)) <|
          Cocone.ext (Iso.refl _) (by rintro ⟨⟩; simp) }⟩

/-- An equivalence of categories maps semisimple objects to semisimple objects, and so is
every object isomorphic to such an image. With the identity functor this says that being
semisimple is invariant under isomorphism. -/
theorem IsSemisimpleObject.of_map_iso (F : C ⥤ D) [F.IsEquivalence] {X : C}
    (h : IsSemisimpleObject X) {Y : D} (e : F.obj X ≅ Y) : IsSemisimpleObject Y := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨f⟩⟩ := h
  exact ⟨n, F.obj ∘ S, F.mapBicone b, fun i => (have := hS i; simple_obj F (S i)),
    nonempty_mapBicone_isBilimit F hb, ⟨e.symm ≪≫ F.mapIso f⟩⟩

/-- An equivalence of categories maps semisimple objects to semisimple objects. -/
theorem IsSemisimpleObject.map_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] {X : C}
    (h : IsSemisimpleObject X) : IsSemisimpleObject (F.obj X) :=
  h.of_map_iso F (Iso.refl _)

/-- A category equivalent to a semisimple category is semisimple. -/
theorem IsSemisimple.of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] [IsSemisimple C] :
    IsSemisimple D :=
  ⟨fun Y => (IsSemisimple.isSemisimpleObject (F.inv.obj Y)).of_map_iso F
    (F.asEquivalence.counitIso.app Y)⟩

/-- Equivalent categories are semisimple together. -/
theorem isSemisimple_congr (e : C ≌ D) : IsSemisimple C ↔ IsSemisimple D :=
  ⟨fun _ => IsSemisimple.of_isEquivalence e.functor,
    fun _ => IsSemisimple.of_isEquivalence e.inverse⟩

end TensorCat
