import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.OppositeShift
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.Transpose
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Transposes of images of classes

An exact functor whose derived functor commutes with dualities takes duals to duals, and the
transpose of the image of a class of extensions is the image of the transpose.

## Main definitions

* `CategoryTheory.Abelian.Ext.mapDual`: the dual of the image of an object.

## Main results

* `CategoryTheory.Abelian.Ext.transpose_mapExactFunctor`
-/

noncomputable section

universe w₁ w₂ w₁' w₂' v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite Pretriangulated.Opposite DerivedCategory

namespace CategoryTheory.Abelian.Ext

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁]
  [HasDerivedCategory.{w₁'} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂] [HasDerivedCategory.{w₂'} C₂]
  {D₁ : (DerivedCategory C₁)ᵒᵖ ⥤ DerivedCategory C₁} [D₁.CommShift ℤ]
  {D₂ : (DerivedCategory C₂)ᵒᵖ ⥤ DerivedCategory C₂} [D₂.CommShift ℤ]
  {F : C₁ ⥤ C₂} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (τ : D₁ ⋙ F.mapDerivedCategory ⟶ F.mapDerivedCategory.op ⋙ D₂)
  {M M' N N' : C₁}

/-- The dual of the image of an object. -/
def mapDual (e : D₁.obj (op ((singleFunctor C₁ 0).obj M)) ≅ (singleFunctor C₁ 0).obj M')
    (h : IsIso (τ.app (op ((singleFunctor C₁ 0).obj M)))) :
    D₂.obj (op ((singleFunctor C₂ 0).obj (F.obj M))) ≅ (singleFunctor C₂ 0).obj (F.obj M') :=
  D₂.mapIso ((F.mapDerivedCategorySingleFunctor 0).app M).op ≪≫
    (@asIso _ _ _ _ (τ.app (op ((singleFunctor C₁ 0).obj M))) h).symm ≪≫
      F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategorySingleFunctor 0).app M'

variable (e : D₁.obj (op ((singleFunctor C₁ 0).obj M)) ≅ (singleFunctor C₁ 0).obj M')
  (f : D₁.obj (op ((singleFunctor C₁ 0).obj N)) ≅ (singleFunctor C₁ 0).obj N')
  (hM : IsIso (τ.app (op ((singleFunctor C₁ 0).obj M))))
  (hN : IsIso (τ.app (op ((singleFunctor C₁ 0).obj N))))

/-- **The transpose of the image of a class is the image of its transpose.** -/
theorem transpose_mapExactFunctor [NatTrans.CommShift τ ℤ] {n : ℕ} (x : Ext.{w₁} M N n) :
    transpose (mapDual τ e hM) (mapDual τ f hN) (x.mapExactFunctor F) =
      (transpose e f x).mapExactFunctor F := by
  ext
  have h₁ : (mapDual τ f hN).inv ≫
      D₂.map ((F.mapDerivedCategorySingleFunctor 0).hom.app N).op =
        (F.mapDerivedCategorySingleFunctor 0).inv.app N' ≫ F.mapDerivedCategory.map f.inv ≫
          τ.app (op ((singleFunctor C₁ 0).obj N)) := by
    simp [mapDual, ← Functor.map_comp, ← op_comp]
  have h₂ : D₂.map ((F.mapDerivedCategorySingleFunctor 0).inv.app M).op ≫
      (mapDual τ e hM).hom = inv (τ.app (op ((singleFunctor C₁ 0).obj M))) ≫
        F.mapDerivedCategory.map e.hom ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app M' := by
    simp [mapDual, ← Functor.map_comp_assoc, ← op_comp]
  have h₃ := ShiftedHom.map_naturality (ShiftedHom.opEquiv (n : ℤ) x.hom) τ
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map,
    ShiftedHom.opEquiv_map] at h₃
  rw [transpose_hom, mapExactFunctor_hom, mapExactFunctor_hom, transpose_hom,
    ← ShiftedHom.comp_mk₀ _ 0 rfl, ← ShiftedHom.mk₀_comp 0 rfl,
    ShiftedHom.opEquiv_comp _ _ (add_zero _), ShiftedHom.opEquiv_comp _ _ (zero_add _),
    ShiftedHom.opEquiv_mk₀, ShiftedHom.opEquiv_mk₀, ShiftedHom.map_comp, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.map_mk₀, ShiftedHom.map_comp, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.map_mk₀]
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Category.assoc]
  rw [← Functor.map_comp, h₂, reassoc_of% h₁, ← reassoc_of% h₃, ← Functor.map_comp,
    IsIso.hom_inv_id_assoc, Functor.map_comp]

end CategoryTheory.Abelian.Ext

end
