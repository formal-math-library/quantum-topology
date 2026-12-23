/-
The dual of the regular module category.
-/
import Canon.Lemmas.Links3.Proofs.TensorCat.ModuleFunctors
import Canon.Other.Proofs.Lemmas.Category.RegularModule
import Canon.Published3.ModuleCategory.RegularDualMonoidal

/-!
# The dual of the regular module category

The proofs send an object `X` of a rigid linear monoidal category to the module functor `- ⊗ X`, in
their own category of module functors.  The isomorphism of that category with the official dual
category takes these functors and their monoidal structure to the official ones.  The isomorphism
of a module functor `F` with `- ⊗ F 𝟙` in the proofs is the only one that is the unit constraint at
the unit object.

## Main results

* `Published3.Links.RegularDual.obj_regularModuleFunctor`: the functors `- ⊗ X` agree.
* `Published3.Links.RegularDual.regularDual_comp`: the functors `X ↦ (- ⊗ X)` agree.
* `Published3.Links.RegularDual.mapIso_εIso` and `Published3.Links.RegularDual.mapIso_μIso`: so do
  their monoidal structures.
* `Published3.Links.RegularDual.eq_mapIso_evalUnitIso_iff`: the isomorphism of `- ⊗ F 𝟙` with `F`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat Published3.Links.ModuleFunctors

namespace Published3.Links.RegularDual

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The module functors `- ⊗ X` agree. -/
theorem obj_regularModuleFunctor (X : C) :
    (endEquivalence k C C).functor.obj (Canon.regularModuleFunctor k X) =
      (ModuleCategory.regularDual k C).obj (.mop X) :=
  rfl

/-- **The dual of the regular module category.**  The functors `X ↦ (- ⊗ X)` agree. -/
theorem regularDual_comp :
    Canon.regularDual k C ⋙ (endEquivalence k C C).functor = ModuleCategory.regularDual k C :=
  rfl

/-- The isomorphisms of the identity functor with `- ⊗ 𝟙` agree. -/
theorem mapIso_εIso : (endEquivalence k C C).functor.mapIso (Canon.regularDualCore k C).εIso =
    (ModuleCategory.regularDualMonoidal k C).εIso :=
  rfl

/-- The isomorphisms of `(- ⊗ Y) ⊗ X` with `- ⊗ (Y ⊗ X)` agree. -/
theorem mapIso_μIso (X Y : Cᴹᵒᵖ) :
    (endEquivalence k C C).functor.mapIso ((Canon.regularDualCore k C).μIso X Y) =
      (ModuleCategory.regularDualMonoidal k C).μIso X Y :=
  rfl

variable {k C}

omit [RigidCategory C] in
/-- A module isomorphism with `- ⊗ X` is determined by its component at the unit object. -/
private theorem iso_ext {X : C} {F : ModuleEnd k C C} {e e' : rightMul k C X ≅ F}
    (h : (ModuleEnd.natTrans e.hom).app (𝟙_ C) = (ModuleEnd.natTrans e'.hom).app (𝟙_ C)) :
    e = e' := by
  have h' : e.hom ≫ e'.inv = 𝟙 _ := by
    ext m
    rw [natTrans_app_eq_whiskerLeft, ModuleEnd.natTrans_comp, NatTrans.comp_app, h,
      ← NatTrans.comp_app, ← ModuleEnd.natTrans_comp, e'.hom_inv_id]
    simp
  exact Iso.ext ((cancel_mono e'.inv).1 (h'.trans e'.hom_inv_id.symm))

/-- **Module functors are right multiplications.**  The isomorphism of `- ⊗ F 𝟙` with `F` in the
proofs is the only one whose component at the unit object is the unit constraint. -/
theorem eq_mapIso_evalUnitIso_iff {F : Canon.ModuleFunctor k C C C}
    {e : (ModuleCategory.regularDual k C).obj (.mop (F.functor.obj (𝟙_ C))) ≅
      (endEquivalence k C C).functor.obj F} :
    e = (endEquivalence k C C).functor.mapIso (Canon.evalUnitIso F) ↔
      (ModuleEnd.natTrans e.hom).app (𝟙_ C) = (λ_ (F.functor.obj (𝟙_ C))).hom := by
  have h₀ : (Canon.evalUnitIso F).hom.natTrans.app (𝟙_ C) = (λ_ (F.functor.obj (𝟙_ C))).hom := by
    change Functor.LaxLeftLinear.μₗ F.functor (𝟙_ C) (𝟙_ C) ≫ F.functor.map (ρ_ (𝟙_ C)).hom = _
    rw [← unitors_equal]
    exact (Functor.LaxLeftLinear.μₗ_unitality F.functor (C := C) (𝟙_ C)).symm
  exact ⟨fun h => h ▸ h₀, fun h => iso_ext (h.trans h₀.symm)⟩

end Published3.Links.RegularDual
