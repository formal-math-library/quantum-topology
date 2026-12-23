import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKeptOnCurve
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.CurveProjection
import Canon.Lemmas.SatakeTheory.ModuleFibre.PullbackDescent

/-!
# The dg points over an operation in a prestack that its chains map to

A morphism from the chains with roots over an operation with the module as output to a prestack
gives a map from the dg points of the automorphic spaces over the operation to the dg points of its
de Rham prestack.  Sections descend along it when the morphism is an equivalence over reduced
algebras.

## Main definitions and results

* `SatakeTheory.ModuleFibre.chainFibre`, `SatakeTheory.ModuleFibre.chainSpaceIso`: the chains over an
  operation and the space of their dg points.
* `SatakeTheory.ModuleFibre.operationMap`: the map.
* `SatakeTheory.ModuleFibre.descends_operationMap`: descent along it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG in
/-- The automorphic spaces are a left fibration over operations and animated algebras when chains
are one over operations and algebras. -/
theorem leftFibrations_globalPoints :
    leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) :=
  leftFibrations_toOperation χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG)

variable (ρ : ModuleOperation.{u + 1})

/-- The prestack of chains over an operation with the module as output. -/
abbrev chainFibre : ClassicalPrestack k :=
  operationFibre (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (ModuleOperation.toOperation.obj ρ)

/-- The dg points of the chains over an operation are those of the automorphic spaces over it. -/
abbrev chainSpaceIso :
    (Prestack.dgPoints (chainFibre hG ρ).deRham : SSet.{u + 1}) ≅
      operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) :=
  fibreSpaceIso (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
    (ModuleOperation.toOperation.obj ρ)

/-- The chains over an operation as chains with roots on the curve. -/
abbrev chainProjection :
    (chainFibre hG ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory :=
  curveProjection χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) ρ

variable {ρ} {Z : ClassicalPrestack k}
  (Φ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- **The dg points over an operation** with the module as output in a prestack that its chains
with roots map to. -/
def operationMap :
    operationPoints (globalOperations χ hχ) (ModuleOperation.toOperation.obj ρ) ⟶
      (Prestack.dgPoints Z.deRham : SSet.{u + 1}) :=
  (chainSpaceIso hG ρ).inv ≫
    Prestack.dgPointsMap (ClassicalPrestack.deRhamMap ((chainProjection hG ρ).comp Φ))

/-- On the dg points of chains it is the morphism. -/
@[reassoc]
theorem chainSpaceIso_hom_operationMap :
    (chainSpaceIso hG ρ).hom ≫ operationMap hG Φ =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap ((chainProjection hG ρ).comp Φ)) := by
  rw [operationMap, Iso.hom_inv_id_assoc]

/-- On an edge of dg points of chains it is the morphism. -/
theorem operationMap_app_chainSpaceIso
    (e : (Prestack.dgPoints (chainFibre hG ρ).deRham : SSet.{u + 1}) _⦋1⦌) :
    (operationMap hG Φ).app _ ((chainSpaceIso hG ρ).hom.app _ e) = (Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap ((chainProjection hG ρ).comp Φ))).app _ e := by
  rw [← chainSpaceIso_hom_operationMap, NatTrans.comp_app_apply]

/-- It lies over the algebras. -/
theorem operationMap_algebra :
    operationMap hG Φ ≫ Prestack.dgPoints.algebra Z.deRham =
      operationPoints.base (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) _ := by
  rw [operationMap, Category.assoc, Prestack.dgPointsMap_algebra, Iso.inv_comp_eq]
  exact (fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _).symm

/-- **Sections descend along it** when the morphism is an equivalence over reduced algebras. -/
theorem descends_operationMap [CharZero k]
    (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence) :
    MarkedPair.Descends (moduleFamilyProj k)
      (lift (Prestack.dgPoints.algebra Z.deRham) (SSet.const (NFin.pt 1)))
      (operationMap hG Φ) := by
  have := quasicategory_moduleBase k
  have hp := innerFibration_moduleFamilyProj k
  exact (descends_deRhamMap hp _ fun R hR => isEquivalence_fibre_curveProjection_comp χ hχ _
    (existsUnique_factor_of_leftFibrations hG) ρ Φ R (hΦ R hR)).comp
      (MarkedPair.descends_of_isIso hp _)

end SatakeTheory.ModuleFibre

end
