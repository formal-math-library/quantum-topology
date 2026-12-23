import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.TwistTransport
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.CurveSigns
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartSigns

/-!
# Sections of the global family at the module

At the position of the module of any tuple the points of the automorphic spaces are bundles on the
curve with a root and a tuple of points.  So crystals on these are the sections there of the family
of all sheaves, and half-twisted ones are the sections that are half-twisted on the curve.

## Main definitions and results

* `SatakeTheory.ModuleFibre.moduleSections`: the functor from crystals to sections, with
  `isEquivalence_moduleSections`.
* `SatakeTheory.ModuleFibre.isHalfTwistedOnCurve_toFamily_iff_isNegatedBy`: the half twist.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open LanglandsTheory.Sections (positionPoints positionBase toParts positionOperation)

namespace SatakeTheory.ModuleFibre

/-- The identity of a tuple as an operation with the module as output. -/
abbrev identityOperation (Y : HeckeActionOperad.{u}) : ModuleOperation.{u} := ⟨Y, Y, 𝟙 Y⟩

/-- No colour acts in an identity. -/
theorem isIdle_identityOperation (Y : HeckeActionOperad.{u + 1}) : IsIdle (identityOperation Y) :=
  Set.eq_empty_of_forall_notMem fun _ h => Bool.false_ne_true h.1

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- Bundles with a root and a tuple of points of a size. -/
abbrev rootedTuples (L : StackLine (bunStack X (hopfGroup k H))) (m : ℕ) : ClassicalPrestack k :=
  (squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))

variable [CharZero k] (Y : HeckeActionOperad.{u + 1})

/-- **Crystals on bundles with a root and a tuple of points as sections at the module.** -/
def moduleSections :
    (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) ⟶
      sectionsOver (moduleFamilyProj k) (positionBase (globalOperations χ hχ)
        (globalAlgebras χ hχ) (ComposableArrows.mk₀ Y) (ModuleOperation.modulePosition Y)) :=
  positionSections (moduleFamilyProj k) (operationMap hG (startFunctor L (identityOperation Y)))
    (operationMap_algebra hG _)

/-- **The sections at the module are crystals** on bundles with a root and a tuple of points. -/
theorem isEquivalence_moduleSections : IsEquivalence (moduleSections hG Y) :=
  isEquivalence_positionSections (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (σ₀ := ComposableArrows.mk₀ Y) (r := ModuleOperation.modulePosition Y)
    (operationMap hG (startFunctor L (identityOperation Y)))
    (operationMap_algebra hG (startFunctor L (identityOperation Y)))
    (innerFibration_moduleFamilyProj k)
    (descends_operationMap hG (startFunctor L (identityOperation Y)) fun R _ =>
      isEquivalence_fibre_startFunctor (isIdle_identityOperation Y) L R)

/-- The values of the sections at the module are those of the crystal. -/
theorem sectionValue_moduleSections (N : (Prestack.QCoh (rootedTuples L Y.size).deRham :
    SSet.{u + 1}) _⦋0⦌) :
    sectionValue ((moduleSections hG Y).app _ N) =
      operationMap hG (startFunctor L (identityOperation Y)) ≫ Prestack.sectionMap _ N :=
  (sectionValue_positionSections (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ)
    (σ₀ := ComposableArrows.mk₀ Y) (r := ModuleOperation.modulePosition Y)
    (operationMap hG (startFunctor L (identityOperation Y)))
    (operationMap_algebra hG (startFunctor L (identityOperation Y))) N).trans
      (_ ≫= (Prestack.sectionMap_eq_qcohFamily N).symm)

/-- **Sections are half-twisted on the curve exactly when their crystal at the module is.** -/
theorem isHalfTwistedOnCurve_toFamily_iff_isNegatedBy
    (v : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)) _⦋0⦌)
    (N : (Prestack.QCoh (rootedTuples L Y.size).deRham : SSet.{u + 1}) _⦋0⦌)
    (h : (valueAt _ _ _ _ (ModuleOperation.modulePosition Y)).app _ v =
      (moduleSections hG Y).app _ N) :
    IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)).app _ v) ↔
      ∀ e ∈ automorphismLoops (prodNeg L (pointsStack X (ULift.{u} (Fin Y.size)))),
        Prestack.IsNegatedBy _ N e := by
  refine (isHalfTwistedOnCurve_toFamily_iff v rfl).trans (Iff.trans ?_
    (isNegatedBy_operationMap_iff hG (fun R _ =>
      isEquivalence_fibre_startFunctor (isIdle_identityOperation Y) L R)
      (prodNegCentre L (pointsStack X (ULift.{u} (Fin Y.size)))) (prodNegCentre_mul_self L _)
      (fun a f hf => startFunctor_map_of_isNegation hf) N))
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  have hs : toParts (globalOperations χ hχ) (ComposableArrows.mk₀ Y)
      (ModuleOperation.modulePosition Y) ≫ sectionValue v =
      operationMap hG (startFunctor L (identityOperation Y)) ≫ Prestack.sectionMap _ N := by
    rw [← sectionValue_moduleSections, ← h]
    exact (sectionValue_restriction _ rfl v).symm
  refine Iff.trans (Iff.of_eq ?_) (isNegationEdge_comp_iff
    (operationMap hG (startFunctor L (identityOperation Y)))
    (operationMap_algebra hG (startFunctor L (identityOperation Y))) N e)
  exact congrArg (fun s : operationPoints (globalOperations χ hχ)
      (ModuleOperation.toOperation.obj (identityOperation Y)) ⟶ moduleFamily k =>
    Prestack.IsNegationEdge ((operationPoints.base (globalOperations χ hχ) (globalAlgebras χ hχ)
      (ModuleOperation.toOperation.obj (identityOperation Y))).app _ ((operationPoints
        (globalOperations χ hχ) (ModuleOperation.toOperation.obj (identityOperation Y))).δ 1 e))
      (s.app _ ((operationPoints (globalOperations χ hχ)
        (ModuleOperation.toOperation.obj (identityOperation Y))).δ 1 e)) (s.app _ e)) hs

end SatakeTheory.ModuleFibre
end
