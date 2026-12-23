/-
The excitations of a gapped boundary and of the bulk.
-/
import Canon.Lemmas.DrinfeldCenter.InheritedEquivalent
import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence
import Canon.Lemmas.StringNet.BulkFusion.CenterEquivalence
import Canon.Lemmas.TensorCat.TubeCenterEquivalence
import Canon.Lemmas.TensorCat.UnitaryCentre
import Canon.Lemmas.TensorCat.UnitaryDual
import Canon.StringNet.BulkExcitation
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.Unitarizable

/-!
# Excitations of the Levin–Wen model with a gapped boundary

The two statements about excitations in the theorem of Kitaev and Kong.

* `StringNet.GappedBoundary.boundaryExcitations`: the dual category with the opposite composition
  is unitary fusion and is the category of boundary excitations with fusion.
* `StringNet.GappedBoundary.bulkExcitations`: the bulk excitations fuse and braid as the Drinfeld
  centre, a unitary modular category that is also the centre of the boundary category.
-/

universe v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace StringNet.GappedBoundary

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusion ℂ C]
  [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [IsCStarModuleCategory C M]

attribute [local instance] TensorCat.oppositeUnitaryModuleEndDagger
  TensorCat.DrinfeldCenter.unitaryHalfBraidingDagger

omit [MonoidalLinear ℂ C] in
/-- **The boundary excitations.** -/
theorem boundaryExcitations (hM : IsIndecomposableModuleCategory C M) :
    IsFusion ℂ (oppositeDualCat ℂ C M) ∧
      IsUnitarizable (oppositeDualCat ℂ C M) ∧
      Nonempty (BoundaryExcitation.FusionEquivalence (k := ℂ) (C := C) (M := M)
        (oppositeDualCat ℂ C M)) := by
  have := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).1
  have := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  refine ⟨FullCentre.isFusion_moduleEnd_mop ℂ C M hM, ?_, BoundaryStrip.nonempty_fusionEquivalence⟩
  obtain ⟨hU, hUC, he⟩ := exists_isCStarFusion_oppositeUnitaryModuleEnd C M hM
  exact ⟨(oppositeUnitaryModuleEnd C M).FullSubcategory, inferInstance, inferInstance,
    inferInstance, inferInstance, hU, inferInstance, hUC, he⟩

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion in
/-- **The bulk excitations.** -/
theorem bulkExcitations [PivotalCategoryB C] [IsSpherical C]
    (hM : IsIndecomposableModuleCategory C M) :
    Nonempty (BulkExcitation ℂ C ≌ DrinfeldCenter C) ∧
    ∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear ℂ (DrinfeldCenter C))
      (_ : Preadditive (DrinfeldCenter (oppositeDualCat ℂ C M)))
      (_ : Linear ℂ (DrinfeldCenter (oppositeDualCat ℂ C M))),
      DrinfeldCenter.IsInherited ℂ C ∧ DrinfeldCenter.IsInherited ℂ (oppositeDualCat ℂ C M) ∧
        IsFusion ℂ (DrinfeldCenter C) ∧
        Nonempty (BulkFusionEquivalence (k := ℂ) (C := C) (DrinfeldCenter C)) ∧
        IsUnitarizableModular (DrinfeldCenter C) ∧
        IsBraidedEquivalent ℂ (DrinfeldCenter C) (DrinfeldCenter (oppositeDualCat ℂ C M)) := by
  have := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).1
  have := (IsUnitaryModuleCategory.finite_semisimple (C := C) (M := M)).2
  obtain ⟨e, -⟩ := TubeCat.exists_karoubi_mat_equivalence ℂ C
  refine ⟨⟨e⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    DrinfeldCenter.isInherited ℂ C, DrinfeldCenter.isInherited ℂ _,
    DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ,
    BulkFusion.nonempty_bulkFusionEquivalence ℂ C, ?_, ?_⟩
  · obtain ⟨hU, hUM, hUC, he⟩ :=
      DrinfeldCenter.exists_isUnitaryModular_unitaryHalfBraiding (C := C)
    exact ⟨(DrinfeldCenter.unitaryHalfBraiding C).FullSubcategory, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, hU, inferInstance, hUM, hUC, he⟩
  · obtain ⟨m, hm⟩ := not_forall.1 hM.1
    exact BoundaryStrip.isBraidedEquivalent_center_oppositeDualCat m hm

end StringNet.GappedBoundary
