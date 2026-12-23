/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.Filtered.ExtTop
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Extensions by the ring along ring isomorphisms

An isomorphism `e` of rings and a semilinear isomorphism of modules give a semilinear isomorphism
of the extensions by the rings.

## Main results

* `FilteredAlgebra.exists_dualExt_addEquiv_of_ringEquiv`
-/

universe u

noncomputable section

open CategoryTheory Abelian MulOpposite

namespace FilteredAlgebra

variable {D D' : Type u} [Ring D] [Ring D'] (e : D ≃+* D')

/-- A ring seen through an isomorphism is the ring. -/
def restrictScalarsSelfIso :
    (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of D' D') ≅ ModuleCat.of D D :=
  letI : Module D D' := Module.compHom D' e.toRingHom
  LinearEquiv.toModuleIso (X₁ := D') (X₂ := D)
    { e.symm.toAddEquiv with
      map_smul' := fun P (x : D') => (map_mul e.symm (e P) x).trans
        (congrArg (· * e.symm x) (e.symm_apply_apply P)) }

theorem restrictScalarsSelfIso_hom_rightScalar (a : Dᵐᵒᵖ) :
    (restrictScalarsSelfIso e).hom ≫ rightScalar a =
      (ModuleCat.restrictScalars e.toRingHom).map (rightScalar (op (e a.unop))) ≫
        (restrictScalarsSelfIso e).hom :=
  ModuleCat.hom_ext <| LinearMap.ext fun (x : D') =>
    show e.symm x * a.unop = e.symm (x * e a.unop) from
      ((map_mul e.symm x (e a.unop)).trans
        (congrArg (e.symm x * ·) (e.symm_apply_apply a.unop))).symm

/-- Conjugation of extensions by isomorphisms is undone by the inverses. -/
theorem ext_conj_conj_symm {X X' Y Y' : ModuleCat.{u} D} (a : X ≅ X') (b : Y ≅ Y') {i : ℕ}
    (x : Ext.{u} X Y i) :
    ((Ext.mk₀ a.hom).comp (((Ext.mk₀ a.inv).comp x (zero_add i)).comp (Ext.mk₀ b.hom) (add_zero i))
      (zero_add i)).comp (Ext.mk₀ b.inv) (add_zero i) = x := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, b.hom_inv_id, a.hom_inv_id,
    Ext.mk₀_id_comp, Ext.comp_mk₀_id]

/-- **Transport of the extensions by the ring.** -/
theorem exists_dualExt_addEquiv_of_ringEquiv {M M' : Type u} [AddCommGroup M] [Module D M]
    [AddCommGroup M'] [Module D' M'] (ε : M ≃+ M') (hε : ∀ P m, ε (P • m) = e P • ε m) (i : ℕ) :
    ∃ T : DualExt.{u} (ModuleCat.of D' M') i ≃+ DualExt.{u} (ModuleCat.of D M) i,
      ∀ (a : Dᵐᵒᵖ) x, T (op (e a.unop) • x) = a • T x := by
  let F := ModuleCat.restrictScalars e.toRingHom
  let εI : ModuleCat.of D M ≅ F.obj (ModuleCat.of D' M') :=
    letI : Module D M' := Module.compHom M' e.toRingHom
    LinearEquiv.toModuleIso (X₁ := M) (X₂ := M') { ε with map_smul' := hε }
  let α := restrictScalarsSelfIso e
  let E := AddEquiv.ofBijective _
    (F.mapExt_bijective_of_preservesProjectiveObjects (ModuleCat.of D' M') (ModuleCat.of D' D') i)
  let P : Ext.{u} (F.obj (ModuleCat.of D' M')) (F.obj (ModuleCat.of D' D')) i ≃+
      Ext.{u} (ModuleCat.of D M) (ModuleCat.of D D) i :=
    { toFun := fun x => ((Ext.mk₀ εI.hom).comp x (zero_add i)).comp (Ext.mk₀ α.hom) (add_zero i)
      invFun := fun x => ((Ext.mk₀ εI.inv).comp x (zero_add i)).comp (Ext.mk₀ α.inv) (add_zero i)
      left_inv := fun x => ext_conj_conj_symm εI.symm α x
      right_inv := fun x => ext_conj_conj_symm εI α.symm x
      map_add' := fun x y => by simp }
  refine ⟨E.trans P, fun a x => ?_⟩
  have h : Ext.mapExactFunctor F (Ext.comp x (Ext.mk₀ (rightScalar (op (e a.unop)))) (add_zero i)) =
      (Ext.mapExactFunctor F x).comp (Ext.mk₀ (F.map (rightScalar (op (e a.unop))))) (add_zero i) :=
    (Ext.mapExactFunctor_comp F _ _ (add_zero i)).trans
      (congrArg (fun y => (Ext.mapExactFunctor F x).comp y (add_zero i))
        (Ext.mapExactFunctor_mk₀ F _))
  show ((Ext.mk₀ εI.hom).comp (Ext.mapExactFunctor F _) (zero_add i)).comp (Ext.mk₀ α.hom)
      (add_zero i) = Ext.comp (((Ext.mk₀ εI.hom).comp (Ext.mapExactFunctor F x) (zero_add i)).comp
        (Ext.mk₀ α.hom) (add_zero i)) (Ext.mk₀ (rightScalar a)) (add_zero i)
  rw [dualExt_smul, h, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, restrictScalarsSelfIso_hom_rightScalar]

end FilteredAlgebra
