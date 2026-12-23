/-
Conjugation of module endofunctors by an equivalence of module categories.
-/
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse

/-!
# Equivalent module categories have tensor equivalent dual categories

Let a monoidal category `C` act on two `k`-linear categories `N` and `M`. An equivalence of
module categories is an equivalence of categories `N ≌ M` whose functor `F` and inverse `K` are
additive, `k`-linear module functors and whose unit and counit are morphisms of module
functors. Conjugation `G ↦ F ⋙ G ⋙ K` then carries module endofunctors of `M` to module
endofunctors of `N`, and it is a tensor equivalence between the dual categories.

* `TensorCat.compModuleStructure`: the composite of two module functors is a module functor
  (all categories in arbitrary universes).
* `TensorCat.ModuleEquivalence k C N M`: equivalences of module categories, with
  `TensorCat.ModuleEquivalence.symm`.
* `TensorCat.ModuleEquivalence.conj`: conjugation as a functor
  `ModuleEnd k C M ⥤ ModuleEnd k C N`, an equivalence of categories
  (`TensorCat.ModuleEquivalence.conjEquivalence`): conjugating back by the inverse gives the
  original endofunctor up to the isomorphism `TensorCat.ModuleEquivalence.symmConjConjIso`.
* `TensorCat.ModuleEquivalence.conjMop`: conjugation between the monoidal opposites, a
  monoidal functor whose unit comparison is the unit of the equivalence
  (`TensorCat.ModuleEquivalence.conjUnitIso`) and whose tensor comparison is its counit
  (`TensorCat.ModuleEquivalence.conjTensorIso`).
* `TensorCat.ModuleEquivalence.isTensorEquivalent_mop_moduleEnd`: the dual categories of
  equivalent module categories are tensor equivalent.
* `TensorCat.ModuleEquivalence.ofFunctor`: a linear module functor that is an equivalence of
  categories is an equivalence of module categories, and
  `TensorCat.isTensorEquivalent_mop_moduleEnd_of_equivalence`: so the dual categories of its
  source and target are tensor equivalent.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section Comp

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]
  {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C P]

/-- The composite of two module functors between module categories in arbitrary universes,
with the composite module structure `G (δ F) ≫ δ G`. -/
@[instance_reducible]
def compModuleStructure (F : M ⥤ N) (G : N ⥤ P) [F.LeftLinear C] [G.LeftLinear C] :
    (F ⋙ G).LeftLinear C where
  μₗ c m := μₗ G c (F.obj m) ≫ G.map (μₗ F c m)
  δₗ c m := G.map (δₗ F c m) ≫ δₗ G c (F.obj m)
  μₗ_naturality_left f m := by
    simp [← Functor.map_comp]
  μₗ_naturality_right c _ _ f := by
    simp [← Functor.map_comp]
  μₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← Functor.map_comp,
      μₗ_associativity]
    simp only [Functor.map_comp, μₗ_associativity_assoc,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc, μₗ_naturality_right_assoc]
  μₗ_unitality m := by
    simp [← Functor.map_comp]
  δₗ_naturality_left f m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc,
      δₗ_naturality_left]
    simp
  δₗ_naturality_right c _ _ f := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc,
      δₗ_naturality_right]
    simp
  δₗ_associativity c c' m := by
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, δₗ_associativity,
      ← Functor.map_comp_assoc]
    simp
  δₗ_unitality_inv m := by
    simp only [Functor.comp_obj, Functor.comp_map, ← Functor.map_comp_assoc,
      ← δₗ_unitality_inv]
  μₗ_comp_δₗ c m := by
    simp only [Functor.comp_obj, Category.assoc, ← Functor.map_comp_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  δₗ_comp_μₗ c m := by
    simp only [Functor.comp_obj, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
      ← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ]
    simp

end Comp

/-- An equivalence of linear module categories over `C`: an equivalence of categories both
of whose functors are additive, `k`-linear module functors, and whose unit and counit are
morphisms of module functors. -/
structure ModuleEquivalence (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] where
  /-- The underlying equivalence of categories. -/
  equiv : N ≌ M
  /-- The functor is additive. -/
  [additiveFunctor : equiv.functor.Additive]
  /-- The functor is `k`-linear. -/
  [linearFunctor : equiv.functor.Linear k]
  /-- The inverse functor is additive. -/
  [additiveInverse : equiv.inverse.Additive]
  /-- The inverse functor is `k`-linear. -/
  [linearInverse : equiv.inverse.Linear k]
  /-- The module structure of the functor. -/
  [leftLinearFunctor : equiv.functor.LeftLinear C]
  /-- The module structure of the inverse functor. -/
  [leftLinearInverse : equiv.inverse.LeftLinear C]
  /-- The counit is a morphism of module functors. -/
  counit_comm (c : C) (m : M) :
    equiv.functor.map (δₗ equiv.inverse c m) ≫ δₗ equiv.functor c (equiv.inverse.obj m) ≫
      c ⊴ₗ equiv.counit.app m = equiv.counit.app (c ⊙ₗ m)
  /-- The unit is a morphism of module functors. -/
  unit_comm (c : C) (x : N) :
    equiv.unit.app (c ⊙ₗ x) ≫ equiv.inverse.map (δₗ equiv.functor c x) ≫
      δₗ equiv.inverse c (equiv.functor.obj x) = c ⊴ₗ equiv.unit.app x

namespace ModuleEquivalence

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The functor of an equivalence of module categories is additive. -/
instance functor_additive (E : ModuleEquivalence k C N M) : E.equiv.functor.Additive :=
  E.additiveFunctor

/-- The functor of an equivalence of module categories is `k`-linear. -/
instance functor_linear (E : ModuleEquivalence k C N M) : E.equiv.functor.Linear k :=
  E.linearFunctor

/-- The inverse functor of an equivalence of module categories is additive. -/
instance inverse_additive (E : ModuleEquivalence k C N M) : E.equiv.inverse.Additive :=
  E.additiveInverse

/-- The inverse functor of an equivalence of module categories is `k`-linear. -/
instance inverse_linear (E : ModuleEquivalence k C N M) : E.equiv.inverse.Linear k :=
  E.linearInverse

/-- The functor of an equivalence of module categories is a module functor. -/
instance functor_leftLinear (E : ModuleEquivalence k C N M) : E.equiv.functor.LeftLinear C :=
  E.leftLinearFunctor

/-- The inverse functor of an equivalence of module categories is a module functor. -/
instance inverse_leftLinear (E : ModuleEquivalence k C N M) : E.equiv.inverse.LeftLinear C :=
  E.leftLinearInverse

/-- The inverse of an equivalence of module categories. -/
def symm (E : ModuleEquivalence k C N M) : ModuleEquivalence k C M N where
  equiv := E.equiv.symm
  additiveFunctor := E.additiveInverse
  linearFunctor := E.linearInverse
  additiveInverse := E.additiveFunctor
  linearInverse := E.linearFunctor
  leftLinearFunctor := E.leftLinearInverse
  leftLinearInverse := E.leftLinearFunctor
  counit_comm c x := by
    have h := E.unit_comm c x
    change E.equiv.inverse.map (δₗ E.equiv.functor c x) ≫
      δₗ E.equiv.inverse c (E.equiv.functor.obj x) ≫ c ⊴ₗ E.equiv.unitInv.app x =
        E.equiv.unitInv.app (c ⊙ₗ x)
    rw [← cancel_epi (E.equiv.unit.app (c ⊙ₗ x)), reassoc_of% h, ← actionHomRight_comp]
    simp
  unit_comm c m := by
    have h := E.counit_comm c m
    change E.equiv.counitInv.app (c ⊙ₗ m) ≫
      E.equiv.functor.map (δₗ E.equiv.inverse c m) ≫
        δₗ E.equiv.functor c (E.equiv.inverse.obj m) = c ⊴ₗ E.equiv.counitInv.app m
    rw [← cancel_mono (c ⊴ₗ E.equiv.counit.app m), Category.assoc, Category.assoc, h,
      ← actionHomRight_comp]
    simp

section Conj

variable (E : ModuleEquivalence k C N M)

/-- The conjugate of a right exact functor by an equivalence is right exact. -/
theorem conjObj_aux (G : ModuleEnd k C M) :
    PreservesFiniteColimits (E.equiv.functor ⋙ G.toFunctor ⋙ E.equiv.inverse) := by
  have h1 : PreservesFiniteColimits E.equiv.functor := inferInstance
  have h2 : PreservesFiniteColimits E.equiv.inverse := inferInstance
  have h3 := comp_preservesFiniteColimits G.toFunctor E.equiv.inverse
  exact comp_preservesFiniteColimits E.equiv.functor (G.toFunctor ⋙ E.equiv.inverse)

/-- The conjugate `F ⋙ G ⋙ K` of a module endofunctor `G` of `M` by an equivalence of module
categories with functor `F : N ⥤ M` and inverse `K`: a module endofunctor of `N`. -/
def conjObj (G : ModuleEnd k C M) : ModuleEnd k C N where
  toFunctor := E.equiv.functor ⋙ G.toFunctor ⋙ E.equiv.inverse
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := E.conjObj_aux G
  leftLinear :=
    letI := compModuleStructure (C := C) G.toFunctor E.equiv.inverse
    compModuleStructure E.equiv.functor (G.toFunctor ⋙ E.equiv.inverse)

/-- The conjugate of a module endofunctor, on objects. -/
@[simp]
theorem conjObj_toFunctor_obj (G : ModuleEnd k C M) (x : N) :
    (E.conjObj G).toFunctor.obj x =
      E.equiv.inverse.obj (G.toFunctor.obj (E.equiv.functor.obj x)) := rfl

/-- The conjugate of a module endofunctor, on morphisms. -/
@[simp]
theorem conjObj_toFunctor_map (G : ModuleEnd k C M) {x y : N} (f : x ⟶ y) :
    (E.conjObj G).toFunctor.map f =
      E.equiv.inverse.map (G.toFunctor.map (E.equiv.functor.map f)) := rfl

/-- The module structure of the conjugate of a module endofunctor, with its source and target
written out. -/
def conjδ (G : ModuleEnd k C M) (c : C) (x : N) :
    E.equiv.inverse.obj (G.toFunctor.obj (E.equiv.functor.obj (c ⊙ₗ x))) ⟶
      c ⊙ₗ E.equiv.inverse.obj (G.toFunctor.obj (E.equiv.functor.obj x)) :=
  E.equiv.inverse.map (G.toFunctor.map (δₗ E.equiv.functor c x)) ≫
    E.equiv.inverse.map (δₗ G.toFunctor c (E.equiv.functor.obj x)) ≫
      δₗ E.equiv.inverse c (G.toFunctor.obj (E.equiv.functor.obj x))

/-- The module structure of the conjugate of a module endofunctor is `conjδ`. -/
theorem δₗ_conjObj (G : ModuleEnd k C M) (c : C) (x : N) :
    δₗ (E.conjObj G).toFunctor c x = E.conjδ G c x := rfl

/-- The module structure of a conjugate is the composite of the three module structures. -/
theorem conjδ_def (G : ModuleEnd k C M) (c : C) (x : N) :
    E.conjδ G c x = E.equiv.inverse.map (G.toFunctor.map (δₗ E.equiv.functor c x)) ≫
      E.equiv.inverse.map (δₗ G.toFunctor c (E.equiv.functor.obj x)) ≫
        δₗ E.equiv.inverse c (G.toFunctor.obj (E.equiv.functor.obj x)) := rfl

/-- Conjugating a morphism of module endofunctors gives a natural transformation that commutes
with the module structures of the conjugates. -/
theorem conjδ_natTrans {G G' : ModuleEnd k C M} (ν : G ⟶ G') (c : C) (x : N) :
    E.conjδ G c x ≫
        c ⊴ₗ E.equiv.inverse.map ((ModuleEnd.natTrans ν).app (E.equiv.functor.obj x)) =
      E.equiv.inverse.map ((ModuleEnd.natTrans ν).app (E.equiv.functor.obj (c ⊙ₗ x))) ≫
        E.conjδ G' c x := by
  have h : G.toFunctor.map (δₗ E.equiv.functor c x) ≫
      δₗ G.toFunctor c (E.equiv.functor.obj x) ≫
        c ⊴ₗ (ModuleEnd.natTrans ν).app (E.equiv.functor.obj x) =
      (ModuleEnd.natTrans ν).app (E.equiv.functor.obj (c ⊙ₗ x)) ≫
        G'.toFunctor.map (δₗ E.equiv.functor c x) ≫
          δₗ G'.toFunctor c (E.equiv.functor.obj x) := by
    rw [ModuleEnd.δₗ_natTrans, NatTrans.naturality_assoc]
  unfold conjδ
  simp only [Category.assoc]
  rw [← δₗ_naturality_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, h]
  simp only [Functor.map_comp, Category.assoc]

/-- The conjugate of a morphism of module endofunctors. -/
def conjMap {G G' : ModuleEnd k C M} (ν : G ⟶ G') : E.conjObj G ⟶ E.conjObj G' :=
  ⟨Functor.whiskerLeft E.equiv.functor
    (Functor.whiskerRight (ModuleEnd.natTrans ν) E.equiv.inverse), E.conjδ_natTrans ν⟩

/-- The components of the conjugate of a morphism of module endofunctors. -/
@[simp]
theorem natTrans_conjMap_app {G G' : ModuleEnd k C M} (ν : G ⟶ G') (x : N) :
    (ModuleEnd.natTrans (E.conjMap ν)).app x =
      E.equiv.inverse.map ((ModuleEnd.natTrans ν).app (E.equiv.functor.obj x)) := rfl

/-- Conjugation of module endofunctors by an equivalence of module categories, as a functor. -/
def conj : ModuleEnd k C M ⥤ ModuleEnd k C N where
  obj := E.conjObj
  map ν := E.conjMap ν
  map_id G := by ext x; simp
  map_comp f g := by ext x; simp

/-- The conjugation functor on objects. -/
@[simp]
theorem conj_obj (G : ModuleEnd k C M) : E.conj.obj G = E.conjObj G := rfl

/-- The conjugation functor on morphisms. -/
@[simp]
theorem conj_map {G G' : ModuleEnd k C M} (ν : G ⟶ G') : E.conj.map ν = E.conjMap ν := rfl

/-- The counit of the equivalence commutes with the module structure of a conjugate. -/
theorem map_conjδ_comp_counit (H : ModuleEnd k C M) (c : C) (x : N) :
    E.equiv.functor.map (E.conjδ H c x) ≫
        δₗ E.equiv.functor c (E.equiv.inverse.obj (H.toFunctor.obj (E.equiv.functor.obj x))) ≫
          c ⊴ₗ E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj x)) =
      E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj (c ⊙ₗ x))) ≫
        H.toFunctor.map (δₗ E.equiv.functor c x) ≫
          δₗ H.toFunctor c (E.equiv.functor.obj x) := by
  rw [conjδ_def]
  simp only [Functor.map_comp, Category.assoc]
  rw [E.counit_comm]
  simp

/-- The comparison `K G F K H F ⟶ K G H F` given by the counit commutes with the module
structures. -/
theorem conjδ_tensor (G H : ModuleEnd k C M) (c : C) (x : N) :
    E.equiv.inverse.map (G.toFunctor.map (E.equiv.functor.map (E.conjδ H c x))) ≫
        E.conjδ G c (E.equiv.inverse.obj (H.toFunctor.obj (E.equiv.functor.obj x))) ≫
          c ⊴ₗ E.equiv.inverse.map (G.toFunctor.map
            (E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj x)))) =
      E.equiv.inverse.map (G.toFunctor.map
          (E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj (c ⊙ₗ x))))) ≫
        E.conjδ (G ⊗ H) c x := by
  have key := congrArg (fun f => E.equiv.inverse.map (G.toFunctor.map f))
    (E.map_conjδ_comp_counit H c x)
  simp only [Functor.map_comp] at key
  rw [E.conjδ_def G, E.conjδ_def (G ⊗ H)]
  simp only [ModuleEnd.tensorObj_toFunctor_map, ModuleEnd.tensorObj_toFunctor_obj,
    ModuleEnd.δₗ_tensorObj, Functor.map_comp, Category.assoc]
  have h2 : E.equiv.inverse.map (δₗ G.toFunctor c (E.equiv.functor.obj (E.equiv.inverse.obj
        (H.toFunctor.obj (E.equiv.functor.obj x))))) ≫
      E.equiv.inverse.map (c ⊴ₗ G.toFunctor.map
        (E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj x)))) =
      E.equiv.inverse.map (G.toFunctor.map
          (c ⊴ₗ E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj x)))) ≫
        E.equiv.inverse.map (δₗ G.toFunctor c (H.toFunctor.obj (E.equiv.functor.obj x))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (δₗ_naturality_right G.toFunctor c _).symm
  rw [← δₗ_naturality_right E.equiv.inverse, reassoc_of% h2, reassoc_of% key]
  rfl

/-- The unit of the equivalence, as an isomorphism from the identity functor of `N` to the
conjugate of the identity functor of `M`. -/
def conjUnitIso : 𝟙_ (ModuleEnd k C N) ≅ E.conjObj (𝟙_ (ModuleEnd k C M)) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun x => E.equiv.unitIso.app x)
    (fun f => E.equiv.unit.naturality f)) (fun c x => by
      change 𝟙 _ ≫ c ⊴ₗ E.equiv.unit.app x =
        E.equiv.unit.app (c ⊙ₗ x) ≫ E.conjδ (𝟙_ (ModuleEnd k C M)) c x
      rw [Category.id_comp, conjδ_def]
      simp [ModuleEnd.δₗ_tensorUnit, E.unit_comm])

/-- The components of the unit comparison are those of the unit of the equivalence. -/
@[simp]
theorem natTrans_conjUnitIso_hom_app (x : N) :
    (ModuleEnd.natTrans E.conjUnitIso.hom).app x = E.equiv.unit.app x := rfl

/-- The components of the inverse of the unit comparison. -/
@[simp]
theorem natTrans_conjUnitIso_inv_app (x : N) :
    (ModuleEnd.natTrans E.conjUnitIso.inv).app x = E.equiv.unitInv.app x := rfl

/-- The counit of the equivalence, as an isomorphism from the composite of two conjugates to
the conjugate of the composite. -/
def conjTensorIso (G H : ModuleEnd k C M) : E.conjObj G ⊗ E.conjObj H ≅ E.conjObj (G ⊗ H) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun x => E.equiv.inverse.mapIso (G.toFunctor.mapIso
      (E.equiv.counitIso.app (H.toFunctor.obj (E.equiv.functor.obj x)))))
    (fun {x y} f => by
      change E.equiv.inverse.map (G.toFunctor.map (E.equiv.functor.map (E.equiv.inverse.map
          (H.toFunctor.map (E.equiv.functor.map f))))) ≫
        E.equiv.inverse.map (G.toFunctor.map (E.equiv.counit.app _)) =
        E.equiv.inverse.map (G.toFunctor.map (E.equiv.counit.app _)) ≫
          E.equiv.inverse.map (G.toFunctor.map (H.toFunctor.map (E.equiv.functor.map f)))
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun g => E.equiv.inverse.map (G.toFunctor.map g))
        (E.equiv.counit_naturality _)))
    (fun c x => (Category.assoc _ _ _).trans (E.conjδ_tensor G H c x))

/-- The components of the tensor comparison are images of those of the counit. -/
@[simp]
theorem natTrans_conjTensorIso_hom_app (G H : ModuleEnd k C M) (x : N) :
    (ModuleEnd.natTrans (E.conjTensorIso G H).hom).app x =
      E.equiv.inverse.map (G.toFunctor.map
        (E.equiv.counit.app (H.toFunctor.obj (E.equiv.functor.obj x)))) := rfl

/-- The components of the inverse of the tensor comparison. -/
@[simp]
theorem natTrans_conjTensorIso_inv_app (G H : ModuleEnd k C M) (x : N) :
    (ModuleEnd.natTrans (E.conjTensorIso G H).inv).app x =
      E.equiv.inverse.map (G.toFunctor.map
        (E.equiv.counitInv.app (H.toFunctor.obj (E.equiv.functor.obj x)))) := rfl

/-- Conjugation by an equivalence of module categories, between the monoidal opposites of
the categories of module endofunctors. -/
def conjMop : (ModuleEnd k C M)ᴹᵒᵖ ⥤ (ModuleEnd k C N)ᴹᵒᵖ where
  obj X := MonoidalOpposite.mop (E.conjObj X.unmop)
  map f := (E.conjMap f.unmop).mop
  map_id X := by apply Quiver.Hom.unmop_inj; ext x; simp
  map_comp f g := by apply Quiver.Hom.unmop_inj; ext x; simp

/-- Conjugation between the monoidal opposites, on objects. -/
@[simp]
theorem conjMop_obj_unmop (X : (ModuleEnd k C M)ᴹᵒᵖ) :
    (E.conjMop.obj X).unmop = E.conjObj X.unmop := rfl

/-- Conjugation between the monoidal opposites, on morphisms. -/
@[simp]
theorem conjMop_map_unmop {X Y : (ModuleEnd k C M)ᴹᵒᵖ} (f : X ⟶ Y) :
    (E.conjMop.map f).unmop = E.conjMap f.unmop := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by an equivalence of module categories is monoidal: the unit of the
equivalence compares the identity functors, its counit compares composites. -/
instance conjMopMonoidal : E.conjMop.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := E.conjUnitIso.mop
      μIso := fun X Y => (E.conjTensorIso Y.unmop X.unmop).mop
      μIso_hom_natural_left := by
        intros; apply Quiver.Hom.unmop_inj; ext x
        simp
      μIso_hom_natural_right := by
        intros; apply Quiver.Hom.unmop_inj; ext x
        simp only [unmop_tensorObj, conjMop_obj_unmop, ModuleEnd.tensorObj_toFunctor_obj,
          conjObj_toFunctor_obj, Functor.mapIso_hom, mopFunctor_map, unmop_comp,
          unmop_whiskerLeft, conjMop_map_unmop, Quiver.Hom.unmop_mop, ModuleEnd.natTrans_comp,
          NatTrans.comp_app, ModuleEnd.natTrans_whiskerRight, natTrans_conjMap_app,
          natTrans_conjTensorIso_hom_app, Functor.comp_obj, Functor.id_obj]
        rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality]
      associativity := by
        intros; apply Quiver.Hom.unmop_inj; ext x
        simp
      left_unitality := by
        intros; apply Quiver.Hom.unmop_inj; ext x
        simp only [unmop_tensorObj, conjMop_obj_unmop, unmop_tensorUnit,
          ModuleEnd.tensorObj_toFunctor_obj, ModuleEnd.tensorUnit_toFunctor_obj,
          conjObj_toFunctor_obj, unmop_hom_leftUnitor, ModuleEnd.natTrans_rightUnitor_hom,
          Functor.mapIso_hom, mopFunctor_map, unmop_comp, unmop_whiskerRight,
          Quiver.Hom.unmop_mop, conjMop_map_unmop, ModuleEnd.natTrans_comp, NatTrans.comp_app,
          ModuleEnd.natTrans_whiskerLeft, natTrans_conjUnitIso_hom_app, conjObj_toFunctor_map,
          natTrans_conjTensorIso_hom_app, Functor.comp_obj, Functor.id_obj,
          natTrans_conjMap_app, CategoryTheory.Functor.map_id, Category.comp_id]
        rw [← Functor.map_comp, ← Functor.map_comp, Equivalence.functor_unit_comp,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      right_unitality := by
        intros; apply Quiver.Hom.unmop_inj; ext x
        simp }

/-- The counit of the equivalence, from the conjugate by the inverse of the conjugate of a
module endofunctor `G` to `G`, commutes with the module structures. -/
theorem symm_conjδ_conjObj (G : ModuleEnd k C M) (c : C) (m : M) :
    (E.equiv.functor.map (E.equiv.inverse.map (G.toFunctor.map
          (E.equiv.functor.map (δₗ E.equiv.inverse c m)))) ≫
        E.equiv.functor.map (E.conjδ G c (E.equiv.inverse.obj m)) ≫
          δₗ E.equiv.functor c (E.equiv.inverse.obj (G.toFunctor.obj
            (E.equiv.functor.obj (E.equiv.inverse.obj m))))) ≫
        c ⊴ₗ (E.equiv.counit.app (G.toFunctor.obj
            (E.equiv.functor.obj (E.equiv.inverse.obj m))) ≫
          G.toFunctor.map (E.equiv.counit.app m)) =
      (E.equiv.counit.app (G.toFunctor.obj
          (E.equiv.functor.obj (E.equiv.inverse.obj (c ⊙ₗ m)))) ≫
        G.toFunctor.map (E.equiv.counit.app (c ⊙ₗ m))) ≫ δₗ G.toFunctor c m := by
  have h1 := E.map_conjδ_comp_counit G c (E.equiv.inverse.obj m)
  have h2 : E.equiv.functor.map (E.equiv.inverse.map (G.toFunctor.map
        (E.equiv.functor.map (δₗ E.equiv.inverse c m)))) ≫
      E.equiv.counit.app (G.toFunctor.obj (E.equiv.functor.obj (c ⊙ₗ E.equiv.inverse.obj m))) =
      E.equiv.counit.app (G.toFunctor.obj
          (E.equiv.functor.obj (E.equiv.inverse.obj (c ⊙ₗ m)))) ≫
        G.toFunctor.map (E.equiv.functor.map (δₗ E.equiv.inverse c m)) :=
    E.equiv.counit_naturality _
  have h3 : δₗ G.toFunctor c (E.equiv.functor.obj (E.equiv.inverse.obj m)) ≫
      c ⊴ₗ G.toFunctor.map (E.equiv.counit.app m) =
      G.toFunctor.map (c ⊴ₗ E.equiv.counit.app m) ≫ δₗ G.toFunctor c m :=
    (δₗ_naturality_right G.toFunctor c _).symm
  have h4 := congrArg G.toFunctor.map (E.counit_comm c m)
  simp only [Functor.map_comp] at h4
  simp only [Category.assoc, actionHomRight_comp]
  rw [reassoc_of% h1, reassoc_of% h2, h3, reassoc_of% h4]

/-- Conjugating a module endofunctor by an equivalence of module categories and then by its
inverse gives back the endofunctor, up to the isomorphism given by the counit. -/
def symmConjConjIso (G : ModuleEnd k C M) : E.symm.conjObj (E.conjObj G) ≅ G :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun m => E.equiv.counitIso.app (G.toFunctor.obj (E.equiv.functor.obj
      (E.equiv.inverse.obj m))) ≪≫ G.toFunctor.mapIso (E.equiv.counitIso.app m))
    (fun {m m'} f => by
      have h1 : E.equiv.functor.map (E.equiv.inverse.map (G.toFunctor.map
            (E.equiv.functor.map (E.equiv.inverse.map f)))) ≫
          E.equiv.counit.app (G.toFunctor.obj (E.equiv.functor.obj (E.equiv.inverse.obj m'))) =
          E.equiv.counit.app (G.toFunctor.obj (E.equiv.functor.obj (E.equiv.inverse.obj m))) ≫
            G.toFunctor.map (E.equiv.functor.map (E.equiv.inverse.map f)) :=
        E.equiv.counit_naturality _
      have h2 := congrArg G.toFunctor.map (E.equiv.counit_naturality f)
      simp only [Functor.map_comp] at h2
      change E.equiv.functor.map (E.equiv.inverse.map (G.toFunctor.map
          (E.equiv.functor.map (E.equiv.inverse.map f)))) ≫
        E.equiv.counit.app _ ≫ G.toFunctor.map (E.equiv.counit.app m') =
        (E.equiv.counit.app _ ≫ G.toFunctor.map (E.equiv.counit.app m)) ≫ G.toFunctor.map f
      rw [reassoc_of% h1, h2, Category.assoc]
      rfl))
    (fun c m => E.symm_conjδ_conjObj G c m)

/-- The components of the isomorphism from the double conjugate of a module endofunctor to
the endofunctor are composites of two components of the counit. -/
@[simp]
theorem natTrans_symmConjConjIso_hom_app (G : ModuleEnd k C M) (m : M) :
    (ModuleEnd.natTrans (E.symmConjConjIso G).hom).app m =
      E.equiv.counit.app (G.toFunctor.obj (E.equiv.functor.obj (E.equiv.inverse.obj m))) ≫
        G.toFunctor.map (E.equiv.counit.app m) := rfl

/-- Conjugation by an equivalence of module categories followed by conjugation by its inverse
is isomorphic to the identity functor. -/
def conjCompSymmConjIso : E.conj ⋙ E.symm.conj ≅ 𝟭 (ModuleEnd k C M) :=
  NatIso.ofComponents (fun G => E.symmConjConjIso G) (fun {G G'} ν => by
    ext m
    have h1 : E.equiv.functor.map (E.equiv.inverse.map ((ModuleEnd.natTrans ν).app
          (E.equiv.functor.obj (E.equiv.inverse.obj m)))) ≫
        E.equiv.counit.app (G'.toFunctor.obj (E.equiv.functor.obj (E.equiv.inverse.obj m))) =
        E.equiv.counit.app (G.toFunctor.obj (E.equiv.functor.obj (E.equiv.inverse.obj m))) ≫
          (ModuleEnd.natTrans ν).app (E.equiv.functor.obj (E.equiv.inverse.obj m)) :=
      E.equiv.counit_naturality _
    have h2 := (ModuleEnd.natTrans ν).naturality (E.equiv.counit.app m)
    change E.equiv.functor.map (E.equiv.inverse.map ((ModuleEnd.natTrans ν).app
        (E.equiv.functor.obj (E.equiv.inverse.obj m)))) ≫
      E.equiv.counit.app _ ≫ G'.toFunctor.map (E.equiv.counit.app m) =
      (E.equiv.counit.app _ ≫ G.toFunctor.map (E.equiv.counit.app m)) ≫
        (ModuleEnd.natTrans ν).app m
    rw [reassoc_of% h1, Category.assoc]
    exact congrArg _ h2.symm)

/-- Conjugation by an equivalence of module categories is an equivalence between the
categories of module endofunctors, with inverse the conjugation by the inverse equivalence. -/
def conjEquivalence : ModuleEnd k C M ≌ ModuleEnd k C N :=
  CategoryTheory.Equivalence.mk E.conj E.symm.conj E.conjCompSymmConjIso.symm
    E.symm.conjCompSymmConjIso

/-- Conjugation by an equivalence of module categories is an equivalence of categories. -/
instance conj_isEquivalence : E.conj.IsEquivalence :=
  E.conjEquivalence.isEquivalence_functor

/-- Conjugation between the monoidal opposites is faithful. -/
instance conjMop_faithful : E.conjMop.Faithful where
  map_injective h :=
    Quiver.Hom.unmop_inj (E.conj.map_injective (congrArg Quiver.Hom.unmop h))

/-- Conjugation between the monoidal opposites is full. -/
instance conjMop_full : E.conjMop.Full where
  map_surjective f :=
    ⟨(E.conj.preimage f.unmop).mop, Quiver.Hom.unmop_inj (E.conj.map_preimage f.unmop)⟩

/-- Conjugation between the monoidal opposites is essentially surjective. -/
instance conjMop_essSurj : E.conjMop.EssSurj where
  mem_essImage X :=
    ⟨MonoidalOpposite.mop (E.conj.objPreimage X.unmop),
      ⟨(E.conj.objObjPreimageIso X.unmop).mop⟩⟩

/-- Conjugation between the monoidal opposites is an equivalence of categories. -/
instance conjMop_isEquivalence : E.conjMop.IsEquivalence where

end Conj

section Linear

variable [Preadditive C] [Linear k C] [ActionLinear k C M] [ActionLinear k C N]
  (E : ModuleEquivalence k C N M)

/-- Conjugation between the monoidal opposites is additive. -/
instance conjMop_additive : E.conjMop.Additive where
  map_add {X Y f g} := by
    apply Quiver.Hom.unmop_inj
    ext x
    exact E.equiv.inverse.map_add (f := (ModuleEnd.natTrans f.unmop).app (E.equiv.functor.obj x))
      (g := (ModuleEnd.natTrans g.unmop).app (E.equiv.functor.obj x))

/-- Conjugation between the monoidal opposites is `k`-linear. -/
instance conjMop_linear : E.conjMop.Linear k where
  map_smul {X Y} f r := by
    apply Quiver.Hom.unmop_inj
    ext x
    exact E.equiv.inverse.map_smul r ((ModuleEnd.natTrans f.unmop).app (E.equiv.functor.obj x))

include E in
/-- Module categories that are equivalent as module categories have tensor equivalent dual
categories: conjugation by the equivalence is a tensor equivalence between the categories of
module endofunctors with the reversed tensor product. -/
theorem isTensorEquivalent_mop_moduleEnd :
    IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ (ModuleEnd k C N)ᴹᵒᵖ :=
  ⟨E.conjMop, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Linear

/-- A linear module functor that is an equivalence of categories is an equivalence of module
categories: its inverse carries the module structure `TensorCat.inverseLeftLinear`, for which
the unit and the counit are morphisms of module functors. -/
noncomputable def ofFunctor (F : N ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C]
    [F.IsEquivalence] : ModuleEquivalence k C N M :=
  letI : F.asEquivalence.functor.LeftLinear C := ‹F.LeftLinear C›
  letI : F.asEquivalence.functor.Additive := ‹F.Additive›
  letI : F.asEquivalence.functor.Linear k := ‹F.Linear k›
  letI : F.asEquivalence.inverse.Additive := F.asEquivalence.inverse_additive
  letI : F.asEquivalence.inverse.Linear k := F.asEquivalence.inverseLinear k
  letI : F.asEquivalence.inverse.LeftLinear C := inverseLeftLinear F.asEquivalence
  { equiv := F.asEquivalence
    counit_comm := map_δₗ_inverse_comp_counit F.asEquivalence
    unit_comm := unit_comp_map_δₗ_comp_δₗ_inverse F.asEquivalence }

end ModuleEquivalence

section General

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- Equivalent module categories have tensor equivalent dual categories: a linear module
functor `N ⥤ M` that is an equivalence of categories induces a tensor equivalence between the
categories of module endofunctors of `M` and of `N`, with the reversed tensor products. -/
theorem isTensorEquivalent_mop_moduleEnd_of_equivalence [ActionLinear k C M]
    [ActionLinear k C N] (F : N ⥤ M) [F.Additive] [F.Linear k] [F.LeftLinear C]
    [F.IsEquivalence] :
    IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ (ModuleEnd k C N)ᴹᵒᵖ :=
  (ModuleEquivalence.ofFunctor (k := k) (C := C) F).isTensorEquivalent_mop_moduleEnd

end General

end TensorCat
