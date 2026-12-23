import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetPoints
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.GoodTensorProducts

/-!
# Forgetting points is a fibration

The map that forgets points, from the composite algebras in pointed spaces to those in spaces, is a
Kan fibration of Kan complexes at every level.

## Main results

* `Supplements.MoritaPair.isPullback_forget`
* `Supplements.MoritaPair.fibration_forget`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat InfinityCat HomotopicalAlgebra
  SSet.modelCategoryQuillen

namespace Supplements

/-- Composition with a left fibration is one of maps into the powers. -/
theorem leftFibrations_gammaAmbientMap {V V' : SSet.{u}} {U : V' ⟶ V} (hU : SSet.leftFibrations U)
    (n : ℕ) (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.leftFibrations (((gammaAmbientMap U n).app k).app K) :=
  SSet.leftFibrations_ihom_map (SSet.leftFibrations_ihom_map
    (FoundationalLemmas.SigmaInfinity.leftFibrations_whiskerRight
      (SSet.leftFibrations_ihom_map hU _) _) _) _

namespace MoritaPair

variable {n : ℕ} (P : MoritaPair n)

/-- The composite algebras in pointed spaces are Kan complexes. -/
theorem kanComplex_pointed (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((P.pointed.obj k).obj K) :=
  Bridge.kanComplex_of_isAlgRows (π := constRows 0 PointedTimes.proj.{0})
    (fun _ => SpacesTimes.isPointedObjects_memberProduct.1)
    ((isAlgRows_constRows_zero_iff _ n _).2 ⟨P.pointedι, P.isEmbedding_pointedι⟩) k K

/-- The composite algebras in spaces are Kan complexes. -/
theorem kanComplex_plain (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((P.plain.obj k).obj K) :=
  Bridge.kanComplex_of_isAlgRows (π := constRows 0 SpacesTimes.proj.{0})
    (fun _ => SpacesTimes.isSymmetricMonoidal_proj)
    ((isAlgRows_constRows_zero_iff _ n _).2 ⟨P.plainι, P.isEmbedding_plainι⟩) k K

/-- Composite algebras in pointed spaces are composite algebras in spaces together with points. -/
theorem isPullback_forget (hn : 1 ≤ n) (k : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsPullback ((P.pointedι.app k).app K) ((P.forget.app k).app K)
      (((gammaAmbientMap PointedTimes.forget n).app k).app K) ((P.plainι.app k).app K) :=
  Supplements.isPullback_forget SpacesTimes.isPointedObjects_memberProduct
    SpacesTimes.isSymmetricMonoidal_proj hn
    (fun _ _ => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
      (SpacesTimes.isCompatibleWithColimitsOfShape_proj small_nDelta_one))
    (fun _ _ => PointedTimes.hasGoodRelativeTensorProducts) P.isEmbedding_plainι
    P.isEmbedding_pointedι P.forget_ι k K

/-- **Forgetting points is a Kan fibration** at every level. -/
theorem fibration_forget (hn : 1 ≤ n) (k : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : Fibration ((P.forget.app k).app K) := by
  have := P.kanComplex_plain k K
  exact SSet.leftFibrations.fibration_of_kanComplex (MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) (P.isPullback_forget hn k K)
    (leftFibrations_gammaAmbientMap (SatakeTheory.ClassifiedFibration.leftFibrations_proj _) n k K))

/-- Forgetting points is a Kan fibration of cells. -/
theorem fibration_forgetCells (hn : 1 ≤ n) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Fibration (P.forgetCells.app K) :=
  P.fibration_forget hn _ _

end MoritaPair

end Supplements
