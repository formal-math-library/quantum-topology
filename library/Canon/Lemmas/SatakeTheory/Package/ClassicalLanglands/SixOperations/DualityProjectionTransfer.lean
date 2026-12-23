import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.TransferSheaf
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingLift
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TransferConstants

/-!
# The two lifts for the transfer bimodule of a smooth morphism

For `f : X ⟶ Y` the sheaf `D_{X→Y}` is a bimodule over `D_X` and `f⁻¹D_Y` on which the constants
act alike. Tensoring with it takes modules with two actions of `D_Y`, and homomorphisms out of it
modules with two actions of `D_X`, to modules over `D_X ⊗ f⁻¹D_Y`.

## Main definitions

* `ClassicalLanglands.transferLiftTensor`, `ClassicalLanglands.transferLiftHom`.
* `ClassicalLanglands.transferLeftLiftTensor`: the same lift for `D_{Y←X}`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The constants act alike on `D_{X→Y}` over `D_X` and `f⁻¹D_Y`. -/
theorem hasConstants_transferBimodule :
    ((transferBimodule f).overInverseImage (isSheaf_transferBimodule f)).HasConstants
      (operatorConstants X) ((operatorConstants Y).pullback f.left.base) :=
  fun {U V} h c t => by
    have hV : (V : Opens X.left.toTopCat) ≤ (Opens.map f.left.base).obj ⊤ := fun _ _ => trivial
    rw [← (operatorConstants Y).toGerms_toRingHom hV]
    refine ((transferBimodule f).overInverseImage_act_toGerms (isSheaf_transferBimodule f) h hV
      _ t).trans ?_
    refine OperatorSetting.operators_ext fun p m => ?_
    exact ((show (functionSetting f).operators U from t).1
        (OperatorSetting.shrink (V₀ := ⊤) (fun _ _ => trivial) p)).map_smul c
          (restrictSections Y inf_le_left m) |>.trans
      (congrArg (c • ·) (OperatorSetting.apply_shrink (show (functionSetting f).operators U from t)
        (V₀ := ⊤) (fun _ _ => trivial) p m fun n => restrictSections_self X _ n))

/-- The tensor product with `D_{X→Y}` over the second action, with the first one carried along. -/
abbrev transferLiftTensor : SheafOfModules.{u} (biOperatorSheaf Y) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) :=
  (transferBimodule f).liftTensor (hasConstants_transferBimodule f)
    (φ := firstFactor Y) (ψ := secondFactor Y) (toE := toBiOperatorSheaf Y)
    (isTensorPair_biOperators Y) (hφ := (rfl : (firstFactor Y).hom =
      firstFactorPresheaf Y ≫ toBiOperatorSheaf Y)) (hψ := (rfl : (secondFactor Y).hom =
      secondFactorPresheaf Y ≫ toBiOperatorSheaf Y))

instance : (transferLiftTensor f).Additive := IsTensorPair.pullbackFunctor_additive ..

/-- Homomorphisms out of `D_{X→Y}` for the first action, with the second one carried along. -/
abbrev transferLiftHom : SheafOfModules.{u} (biOperatorSheaf X) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) :=
  (transferBimodule f).liftHom (hasConstants_transferBimodule f)
    (φ := firstFactor X) (ψ := secondFactor X) (toE := toBiOperatorSheaf X)
    (isTensorPair_biOperators X) (hφ := (rfl : (firstFactor X).hom =
      firstFactorPresheaf X ≫ toBiOperatorSheaf X)) (hψ := (rfl : (secondFactor X).hom =
      secondFactorPresheaf X ≫ toBiOperatorSheaf X))

instance : (transferLiftHom f).Additive := IsTensorPair.liftFunctor_additive ..

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

/-- The tensor product with `D_{Y←X}` over the first action, with the second one carried along. -/
abbrev transferLeftLiftTensor : SheafOfModules.{u} (biOperatorSheaf X) ⥤ SheafOfModules.{u}
    (pairSheaf (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) :=
  RelativeBimodule.secondTensor (hasConstants_transferBimoduleLeft f)
    (isTensorPair_biOperators X).symm (hφ := (rfl : (secondFactor X).hom =
      secondFactorPresheaf X ≫ toBiOperatorSheaf X)) (hπ := (rfl : (firstFactor X).hom =
      firstFactorPresheaf X ≫ toBiOperatorSheaf X))

variable [Flat f.left]

/-- For a flat morphism of smooth schemes tensoring over the second action is exact. -/
theorem preservesHomology_transferLiftTensor : (transferLiftTensor f).PreservesHomology :=
  (transferBimodule f).preservesHomology_liftTensor _ _ _ _ (isStalkFlat_transferBimodule f)

/-- For a flat morphism of smooth schemes homomorphisms out of `D_{X→Y}` keep K-injective
complexes. -/
theorem isKInjective_onComplexes_transferLiftHom
    (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) [I.IsKInjective] :
    ((RelativeBimodule.onComplexes (transferLiftHom f)).obj I).IsKInjective :=
  RelativeBimodule.isKInjective_congr ((transferBimodule f).isKInjective_onComplexes_liftHom
    (hasConstants_transferBimodule f) (isTensorPair_biOperators X) (toE := toBiOperatorSheaf X)
    (φ := firstFactor X) (ψ := secondFactor X) rfl rfl (isStalkFlat_transferBimodule f) I) rfl

end SatakePackage.ClassicalLanglands

end
