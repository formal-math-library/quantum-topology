/-
Tensoring with an object on the left as a module endofunctor of the regular module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Braiding
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.Transfer

/-!
# Alpha induction on the regular module

For an object `x` of a braided monoidal 2-category, `m ↦ x ⊗ m` is a module endofunctor of the
regular module: `c ⊗ (x ⊗ m) ⟶ x ⊗ (c ⊗ m)` is the braiding of `c` and `x` between associators.
The hexagonator `hexS` makes the braiding with `x` lie over it, so the axioms descend from the
free module 2-functor at `x`.

## Main definitions

* `FarTopology.Fusion.actApp`: the comparison.
* `FarTopology.Fusion.hexComparison`: the hexagonator as a comparison of module 2-functors.
* `FarTopology.Fusion.actTransfer`, `FarTopology.Fusion.regularAct`: the module endofunctor.
* `FarTopology.Fusion.braidModuleTrans`: the braiding from the free one to it.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}

section Comparison

variable (β : Braiding MB.toTensorAssociator) (x : B)

/-- The comparison `c ⊗ (x ⊗ m) ⟶ x ⊗ (c ⊗ m)`: the braiding between associators. -/
def actApp (c m : B) : MB.tensorObj c (MB.tensorObj x m) ⟶ MB.tensorObj x (MB.tensorObj c m) :=
  MB.assocInvApp c x m ≫ MB.tensorHom (β.bApp c x) (𝟙 m) ≫ MB.assocApp x c m

/-- Its naturality cells. -/
def actAppNat {c c' m m' : B} (f : c ⟶ c') (y : m ⟶ m') :
    MB.tensorHom f (MB.tensorHom (𝟙 x) y) ≫ actApp β x c' m' ≅
      actApp β x c m ≫ MB.tensorHom (𝟙 x) (MB.tensorHom f y) :=
  pasteNat (MB.assocInvNat f (𝟙 x) y)
    (pasteNat (MB.tensorNat (β.bNat f (𝟙 x)) (idNat y)) (MB.assocNat (𝟙 x) f y))

/-- The comparison is an equivalence. -/
theorem isEquivalence_actApp (c m : B) : Bicategory.IsEquivalence (actApp β x c m) := by
  refine IsEquivalence.comp ⟨MB.assocApp c x m, ⟨(MB.assocCounitIso c x m).symm⟩,
    ⟨(MB.assocUnitIso c x m).symm⟩⟩ (IsEquivalence.comp ?_ ?_)
  · exact SymBicatGeneral.isEquivalence_pseudofunctor_map
      ((ModuleTwoCategory.regular MB).freePseudofunctor m)
      (isEquivalence_bApp β c x)
  · exact ⟨MB.assocInvApp x c m, ⟨MB.assocUnitIso x c m⟩, ⟨MB.assocCounitIso x c m⟩⟩

variable {β} (H : Hexagonators β)

/-- The hexagonator followed by an associator, with the cancelling pair inserted. -/
def hexComparison (c m : B) :
    MB.assocInvApp c m x ≫ β.bApp (MB.tensorObj c m) x ≅
      MB.tensorHom (𝟙 c) (β.bApp m x) ≫ actApp β x c m :=
  whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ (MB.assocCounitIso x c m).symm ≪≫
      (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (H.hexS c m x) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _)

/-- The hexagonator comparisons are natural. -/
theorem hexComparison_naturality {c c' m m' : B} (f : c ⟶ c') (y : m ⟶ m') :
    SquareComm (pasteNat (MB.assocInvNat f y (𝟙 x)) (β.bNat (MB.tensorHom f y) (𝟙 x)))
      (pasteNat (MB.tensorNat (idNat f) (β.bNat y (𝟙 x))) (actAppNat β x f y))
      (hexComparison x H c m).hom (hexComparison x H c' m').hom := by
  have h : SquareComm _ _ (H.hexS c m x).hom (H.hexS c' m' x).hom :=
    H.hexS_naturality f y (𝟙 x)
  have hc : SquareComm (pasteNat (MB.assocInvNat (𝟙 x) f y) (MB.assocNat (𝟙 x) f y))
      (idNat (MB.tensorHom (𝟙 x) (MB.tensorHom f y)))
      (MB.assocCounitIso x c m).hom (MB.assocCounitIso x c' m').hom :=
    MB.associator.counit.hom.as.naturality ((𝟙 x ×ₘ f) ×ₘ y)
  refine SquareComm.comp (((SquareComm.inv _ _ (SquareComm.rightUnitor_hom _)).comp
    (((SquareComm.inv _ _ hc).whiskerLeft _).comp
      (SquareComm.associator_inv _ _ _))).whiskerLeft _) ?_
  exact (SquareComm.associator_inv _ _ _).comp ((h.whiskerRight _).comp
    ((SquareComm.associator_hom _ _ _).comp ((SquareComm.associator_hom _ _ _).whiskerLeft _)))

/-- The data that carries the free module endofunctor at `x` to tensoring with `x` on the
left. -/
def actTransfer : EquivalenceTransfer ((ModuleTwoCategory.regular MB).freeFunctor x)
    ((ModuleTwoCategory.regular MB).actBy x) where
  trans := braidTrans β x
  isEquivalence_app m := isEquivalence_bApp β m x
  χApp c m := actApp β x c m
  isEquivalence_χApp c m := isEquivalence_actApp β x c m
  χSq c m := (hexComparison x H c m).symm
  χNat f y := actAppNat β x f y
  squareComm_χNat {c c' m m'} f y := by
    have h := (core_cube_iff _ _ _ _ _ _).1 (hexComparison_naturality x H f y)
    rw [← show ((ModuleTwoCategory.regular MB).actNat (idNat f)
        ((braidTrans β x).naturality y)).symm =
      (ModuleTwoCategory.regular MB).actNat (idNat f).symm (transSq (braidTrans β x) y) from
      (ModuleTwoCategory.regular MB).actNat_symm _ _]
    exact h

/-- **Alpha induction on the regular module**: `m ↦ x ⊗ m` as a module endofunctor. -/
def regularAct : ModuleTwoFunctor (ModuleTwoCategory.regular MB) (ModuleTwoCategory.regular MB) :=
  (actTransfer x H).module

/-- The braiding with `x` from the free module endofunctor at `x`. -/
def braidModuleTrans :
    (ModuleTwoCategory.regular MB).freeFunctor x ⟶ regularAct x H :=
  (actTransfer x H).transformation

end Comparison

end FarTopology.Fusion
