/-
The monoidal category of bimodule endofunctors as a dual category.
-/
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingModule
import Canon.TensorCat.TC.Bicategory
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Bimodule endofunctors as a dual category

For a finite bimodule category `M` from `C` to `D`, the bimodule endofunctors of `M` form a
monoidal category under composition in diagrammatic order.

* `TensorCat.FinBimodCat.ofPairModuleEnd`: the monoidal functor to it from the opposite of the
  dual category of `C × Dᵐᵒᵖ`, an equivalence.
* `TensorCat.FinTensorCat.Product.ofModuleEnd P M`: for a presentation `P` of `A` as `C ⊠ Dᵐᵒᵖ`,
  the monoidal equivalence to it from the opposite of the dual category of `A` on `M`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v

variable {k : Type w} [Field k] {C D A : FinTensorCat.{w, v, v + 1} k}

namespace FinBimodCat

attribute [local instance] BimoduleCategory.prodAction

variable (M : FinBimodCat k C D)

/-- Composites of bimodule endofunctors made from module endofunctors. -/
def ofPairTensorIso (F G : ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier) :
    BimoduleFunctor.comp (BimoduleCategory.ofModuleEndObj F) (BimoduleCategory.ofModuleEndObj G) ≅
      BimoduleCategory.ofModuleEndObj (G ⊗ F) where
  hom := ⟨𝟙 _, by
    constructor
    · intro c m
      change (G.toFunctor.map (BimoduleCategory.leftLineator (D := D.carrier) F.toFunctor c m).hom ≫
          (BimoduleCategory.leftLineator (D := D.carrier) G.toFunctor c
            (F.toFunctor.obj m)).hom) ≫ c ⊴ₗ 𝟙 (G.toFunctor.obj (F.toFunctor.obj m)) =
        𝟙 (G.toFunctor.obj (F.toFunctor.obj (c ⊙ₗ m))) ≫
          (BimoduleCategory.leftLineator (D := D.carrier) (G ⊗ F).toFunctor c m).hom
      rw [BimoduleCategory.leftLineator_tensorObj]
      simp
    · intro m d
      change (G.toFunctor.map
          (BimoduleCategory.rightLineator (C := C.carrier) F.toFunctor m d).hom ≫
          (BimoduleCategory.rightLineator (C := C.carrier) G.toFunctor
            (F.toFunctor.obj m) d).hom) ≫ 𝟙 (G.toFunctor.obj (F.toFunctor.obj m)) ⊵ᵣ d =
        𝟙 (G.toFunctor.obj (F.toFunctor.obj (m ⊙ᵣ d))) ≫
          (BimoduleCategory.rightLineator (C := C.carrier) (G ⊗ F).toFunctor m d).hom
      rw [BimoduleCategory.rightLineator_tensorObj]
      simp⟩
  inv := ⟨𝟙 _, by
    constructor
    · intro c m
      change (BimoduleCategory.leftLineator (D := D.carrier) (G ⊗ F).toFunctor c m).hom ≫
          c ⊴ₗ 𝟙 (G.toFunctor.obj (F.toFunctor.obj m)) =
        𝟙 (G.toFunctor.obj (F.toFunctor.obj (c ⊙ₗ m))) ≫
          G.toFunctor.map (BimoduleCategory.leftLineator (D := D.carrier) F.toFunctor c m).hom ≫
            (BimoduleCategory.leftLineator (D := D.carrier) G.toFunctor c
              (F.toFunctor.obj m)).hom
      rw [BimoduleCategory.leftLineator_tensorObj]
      simp
    · intro m d
      change (BimoduleCategory.rightLineator (C := C.carrier) (G ⊗ F).toFunctor m d).hom ≫
          𝟙 (G.toFunctor.obj (F.toFunctor.obj m)) ⊵ᵣ d =
        𝟙 (G.toFunctor.obj (F.toFunctor.obj (m ⊙ᵣ d))) ≫
          G.toFunctor.map (BimoduleCategory.rightLineator (C := C.carrier) F.toFunctor m d).hom ≫
            (BimoduleCategory.rightLineator (C := C.carrier) G.toFunctor
              (F.toFunctor.obj m) d).hom
      rw [BimoduleCategory.rightLineator_tensorObj]
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (Category.id_comp _)
  inv_hom_id := BimoduleFunctor.hom_ext (Category.id_comp _)

/-- The identity bimodule endofunctor comes from the identity module endofunctor. -/
def ofPairUnitIso :
    BimoduleFunctor.id k C.carrier D.carrier M.carrier ≅
      BimoduleCategory.ofModuleEndObj (𝟙_ (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)) where
  hom := ⟨𝟙 _, by
    constructor
    · intro c m
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ 𝟙 m = 𝟙 (c ⊙ₗ m) ≫ (BimoduleCategory.leftLineator (D := D.carrier)
        (𝟙_ (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)).toFunctor c m).hom
      rw [BimoduleCategory.leftLineator_tensorUnit]
      simp
    · intro m d
      change 𝟙 (m ⊙ᵣ d) ≫ 𝟙 m ⊵ᵣ d = 𝟙 (m ⊙ᵣ d) ≫ (BimoduleCategory.rightLineator (C := C.carrier)
        (𝟙_ (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)).toFunctor m d).hom
      rw [BimoduleCategory.rightLineator_tensorUnit]
      simp⟩
  inv := ⟨𝟙 _, by
    constructor
    · intro c m
      change (BimoduleCategory.leftLineator (D := D.carrier)
        (𝟙_ (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)).toFunctor c m).hom ≫ c ⊴ₗ 𝟙 m =
          𝟙 (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m)
      rw [BimoduleCategory.leftLineator_tensorUnit]
      simp
    · intro m d
      change (BimoduleCategory.rightLineator (C := C.carrier)
        (𝟙_ (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)).toFunctor m d).hom ≫ 𝟙 m ⊵ᵣ d =
          𝟙 (m ⊙ᵣ d) ≫ 𝟙 (m ⊙ᵣ d)
      rw [BimoduleCategory.rightLineator_tensorUnit]
      simp⟩
  hom_inv_id := BimoduleFunctor.hom_ext (Category.id_comp _)
  inv_hom_id := BimoduleFunctor.hom_ext (Category.id_comp _)

attribute [local instance] pairAction

/-- The opposite of the dual category of `C × Dᵐᵒᵖ`, as bimodule endofunctors. -/
def ofPairModuleEnd :
    (ModuleEnd k (C.carrier × D.mop.carrier) M.carrier)ᴹᵒᵖ ⥤ EndMonoidal M :=
  unmopFunctor _ ⋙ BimoduleCategory.ofModuleEnd k C.carrier D.carrier M.carrier

/-- The transformation that `ofPairModuleEnd` attaches to a morphism has the same components. -/
@[simp]
theorem ofPairModuleEnd_map_val_app
    {F G : (ModuleEnd k (C.carrier × D.mop.carrier) M.carrier)ᴹᵒᵖ} (η : F ⟶ G) (m : M.carrier) :
    (M.ofPairModuleEnd.map η).1.app m = (ModuleEnd.natTrans η.unmop).app m :=
  rfl

instance : M.ofPairModuleEnd.IsEquivalence :=
  haveI : (unmopFunctor (ModuleEnd k (C.carrier × D.carrierᴹᵒᵖ) M.carrier)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  haveI := BimoduleCategory.isEquivalence_ofModuleEnd
    (k := k) (C := C.carrier) (D := D.carrier) (M := M.carrier)
  inferInstanceAs (unmopFunctor _ ⋙
    BimoduleCategory.ofModuleEnd k C.carrier D.carrier M.carrier).IsEquivalence

/-- The passage to bimodule endofunctors is monoidal. -/
instance ofPairModuleEndMonoidal : M.ofPairModuleEnd.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := M.ofPairUnitIso
      μIso := fun F G => M.ofPairTensorIso F.unmop G.unmop
      μIso_hom_natural_left := fun {F F'} η G => BimoduleFunctor.hom_ext (by
        ext m
        change G.unmop.toFunctor.map ((ModuleEnd.natTrans η.unmop).app m) ≫ 𝟙 _ =
          𝟙 _ ≫ G.unmop.toFunctor.map ((ModuleEnd.natTrans η.unmop).app m)
        simp)
      μIso_hom_natural_right := fun {G G'} F η => BimoduleFunctor.hom_ext (by
        ext m
        change (ModuleEnd.natTrans η.unmop).app (F.unmop.toFunctor.obj m) ≫ 𝟙 _ =
          𝟙 _ ≫ (ModuleEnd.natTrans η.unmop).app (F.unmop.toFunctor.obj m)
        simp)
      associativity := fun F G H => BimoduleFunctor.hom_ext (by
        ext m
        change H.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      left_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = F.unmop.toFunctor.map (𝟙 m) ≫ 𝟙 _ ≫ 𝟙 _
        simp)
      right_unitality := fun F => BimoduleFunctor.hom_ext (by
        ext m
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp) }

end FinBimodCat

namespace FinTensorCat.Product

attribute [local instance] FinBimodCat.pairAction

variable (P : Product C D.mop A) (M : FinBimodCat k C D)

/-- The opposite of the dual category of `A` on `M`, as bimodule endofunctors. -/
noncomputable def ofModuleEnd :
    letI := P.envelopingModuleAction M
    (ModuleEnd k A.carrier M.carrier)ᴹᵒᵖ ⥤ EndMonoidal M :=
  letI := P.envelopingModuleAction M
  ((P.envelopingLinearOver M).restrictModuleEnd (k := k)).mopLift ⋙ M.ofPairModuleEnd

/-- The passage to bimodule endofunctors is monoidal. -/
noncomputable instance ofModuleEndMonoidal :
    letI := P.envelopingModuleAction M
    (P.ofModuleEnd M).Monoidal :=
  letI := P.envelopingModuleAction M
  inferInstanceAs (((P.envelopingLinearOver M).restrictModuleEnd (k := k)).mopLift ⋙
    M.ofPairModuleEnd).Monoidal

/-- The transformation under a morphism in the image of `ofModuleEnd`. -/
theorem ofModuleEnd_map_val_app :
    letI := P.envelopingModuleAction M
    ∀ {F G : (ModuleEnd k A.carrier M.carrier)ᴹᵒᵖ} (η : F ⟶ G) (m : M.carrier),
      ((P.ofModuleEnd M).map η).1.app m = (ModuleEnd.natTrans η.unmop).app m :=
  fun _ _ => rfl

/-- **Bimodule endofunctors are the opposite of the dual category of `A ≅ C ⊠ Dᵐᵒᵖ`.** -/
theorem isEquivalence_ofModuleEnd :
    letI := P.envelopingModuleAction M
    (P.ofModuleEnd M).IsEquivalence :=
  letI := P.envelopingModuleAction M
  haveI := (P.envelopingLinearOver M).isEquivalence_restrictModuleEnd P.isRexDense_functor
    (P.isRightExactBilinear_envelopingAction M) M.isFiniteAbelian.abelian
  inferInstanceAs (((P.envelopingLinearOver M).restrictModuleEnd (k := k)).mopLift ⋙
    M.ofPairModuleEnd).IsEquivalence

end FinTensorCat.Product

end TensorCat
