import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassesBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethExternal

/-!
# The classes of an external product

For quasi-coherent modules `A` and `B` the products of families of classes out of the functions
are bijective onto the families of classes of `A ⊠ B`, by the Künneth formula and as the degrees
are bounded. So classes bijective onto those of the factors give an equivalence of their tensor
product with the classes of the product.

## Main results

* `LanglandsSatake.bijective_lift_productClasses`
* `LanglandsSatake.exists_classes_kunneth`
-/

universe w t u₁ u₂ u₃ v₁ v₂ v₃ u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison

open scoped TensorProduct

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Generic

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X X' : C₁} {Y Y' : C₂}

/-- Products of classes are bijective when the Künneth formula holds and the degrees are bounded. -/
theorem bijective_lift_productClasses_of_bounded
    (hK : ∀ n, Function.Bijective (ExtExternal.product (k := k) B X' Y Y' X n))
    (hX : ∃ a, ∀ n, a ≤ n → ∀ x : Ext.{w} X X' n, x = 0)
    (hY : ∃ b, ∀ n, b ≤ n → ∀ y : Ext.{w} Y Y' n, y = 0)
    (hXY : ∃ c, ∀ n, c ≤ n →
      Subsingleton (Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n)) :
    Function.Bijective (TensorProduct.lift (productClasses.{t, w} k B X X' Y Y')) := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨c, hc⟩ := hXY
  exact bijective_lift_gradedComp B _ (fun _ _ => rfl) hK (a + b + c)
    (fun n hn => subsingleton_of_forall_eq 0 (ha n (by omega)))
    (fun n hn => subsingleton_of_forall_eq 0 (hb n (by omega))) fun n hn => hc n (by omega)

end Generic

variable {k : Type u} [Field k] [CharZero k] {X Y : SmoothVariety k}
  [Smooth X.obj.hom] [Smooth Y.obj.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj)))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (hA : isQuasicoherentDModule X.obj A) (hB : isQuasicoherentDModule Y.obj B)

omit [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X.obj))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))] in
include hA hB in
/-- The classes of an external product out of the product of the functions are bounded. -/
theorem exists_bound_ext_externalProduct :
    ∃ N, ∀ n, N ≤ n → Subsingleton (Ext.{w}
      (((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj (structureModule Y.obj))
      (((externalProduct X.obj Y.obj).obj A).obj B) n) := by
  have : Smooth (X.obj ⨯ Y.obj).hom := (prodVariety X Y).property.1
  have : IsSeparated (X.obj ⨯ Y.obj).hom := (prodVariety X Y).property.2.1
  have : QuasiCompact (X.obj ⨯ Y.obj).hom := (prodVariety X Y).property.2.2
  let e := externalProductStructureIso X.obj Y.obj (structureModule X.obj) ≪≫
    transferPullbackEvalIso (prod.fst : X.obj ⨯ Y.obj ⟶ X.obj)
  refine (exists_bound_ext_structureModule.{w}
    (isQuasicoherentDModule_externalProduct X.obj Y.obj hA hB)).imp fun N hN n hn => ?_
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h := congrArg (fun z => (Ext.mk₀ e.hom).comp z (zero_add n))
    (hN n hn ((Ext.mk₀ e.inv).comp x (zero_add n)))
  simpa using h

include hA hB in
/-- **The classes of an external product are the products of classes.** -/
theorem bijective_lift_productClasses :
    Function.Bijective (TensorProduct.lift (productClasses.{u, w} k (externalProduct X.obj Y.obj)
      (structureModule X.obj) A (structureModule Y.obj) B)) := by
  have := ClassicalLanglands.enoughInjectives_differentialOperatorSheaf X.obj
  have := ClassicalLanglands.enoughInjectives_differentialOperatorSheaf Y.obj
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.2.1
  have := Y.property.2.2
  exact bijective_lift_productClasses_of_bounded (externalProduct X.obj Y.obj)
    (bijective_product_externalProduct hA hB)
    (exists_bound_ext_structureModule hA) (exists_bound_ext_structureModule hB)
    (exists_bound_ext_externalProduct hA hB)

variable {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext.{w} (structureModule X.obj) A n) (hfA : Function.Bijective fA)
  (fB : HB →ₗ[k] ∀ n, Ext.{w} (structureModule Y.obj) B n) (hfB : Function.Bijective fB)
  {O : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj))}
  (v : O ≅ ((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj (structureModule Y.obj))

include hA hB hfA hfB in
/-- **The Künneth equivalence**: classes of the factors give those of the product. -/
theorem exists_classes_kunneth :
    ∃ e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} O (((externalProduct X.obj Y.obj).obj A).obj B) n,
      ∀ x y, e (x ⊗ₜ y) = gradedPre v.hom
        (productClasses.{u, w} k (externalProduct X.obj Y.obj) (structureModule X.obj) A
          (structureModule Y.obj) B (fA x) (fB y)) :=
  ⟨(TensorProduct.congr (LinearEquiv.ofBijective fA hfA) (LinearEquiv.ofBijective fB hfB)).trans
    ((LinearEquiv.ofBijective _ (bijective_lift_productClasses hA hB)).trans
      (gradedPreEquiv k v)), fun _ _ => rfl⟩

end SatakePackage.LanglandsSatake

end
