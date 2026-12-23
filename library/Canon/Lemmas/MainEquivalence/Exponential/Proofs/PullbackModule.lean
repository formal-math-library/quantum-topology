import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistExponential
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PullbackFunction
import Canon.Lemmas.MainEquivalence.Exponential.TwistedFunctions

/-!
# Pull-backs of the exponential crystal are modules

The pull-back of the exponential crystal along a function `ψ` is, on a smooth affine scheme with
coordinates, the crystal of the functions with the connection `d + dψ`.

## Main results

* `LanglandsStatement.IsExponentialCrystal.exists_twistedFunctions_iso`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals CommDGAlgCat AlgebraicGeometry
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace LanglandsStatement

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {σ : Type u} [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]
  {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

include σ in
/-- **The pull-back of the exponential crystal** along a function `ψ` is the crystal of the
functions with the connection `d + dψ`. -/
theorem IsExponentialCrystal.exists_twistedFunctions_iso (he : IsExponentialCrystal e)
    (G : (schemePointsPrestack X).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory) :
    Nonempty (LeftClass.hoObj ((restrictSchemeDeRham p).app _
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap G)).app _ e)) ≅
      LeftClass.hoObj ((restrictFiniteType k R).app _
        ((PointModels.crystalSections (PointModels.isResolved_standard k R)).app _
          (ComposableArrows.mk₀ (PointModels.singleComplex
            (twistedFunctions (k := k) (lineValue G (specPoint p)))))))) := by
  let hQ := PointModels.isResolved_standard k R
  let c := ClassicalPrestack.deRhamMap G
  obtain ⟨N, -, ⟨θ⟩⟩ := exists_single_iso_schemeDeRham (σ := σ) p
    (x := (Prestack.underlyingPullback c).app _ e)
    fun d => Prestack.nonempty_iso_value_structureSheaf_of_isFrame d fun M hM j =>
      he.1.exists_isFrame_pullback c d M hM j
  obtain ⟨H, hH₀, hH₁, hN, hA, hI⟩ := exists_transformation_crystal p θ
  obtain ⟨x, hx, h⟩ := exists_elementsLift_pullback p c
  have hH₀' : ι₀ ≫ H = nerveMap (elementsLift ((finiteTypePoints k R).ι ⋙
      (PointModels.standard k R).alg ⋙ algebraConstantForms k) x hx) ≫ classesFamily e := by
    refine hH₀.trans ((congrArg (_ ≫ ·)
      (LanglandsTheory.HeckeAction.sectionMap_underlyingPullback c e)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  let ψ : R := lineValue G (specPoint p)
  obtain ⟨a, ha₀, had, ha⟩ := PointModels.exists_modelCycle hQ (ClassicalPoint.universal k R) ψ
  have hu : finiteTypePoints k R (ClassicalPoint.universal k R) :=
    show Algebra.FiniteType k R from inferInstance
  have hw : finiteTypePoints k R (firstOrderPoint k R) :=
    have : Module.Finite R (TrivSqZeroExt R R) := inferInstanceAs (Module.Finite R (R × R))
    show Algebra.FiniteType k (TrivSqZeroExt R R) from
      Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  obtain ⟨m, hm, hT⟩ := exists_horizontal_frame hH₀' hH₁ hN hA hI he.1 hQ hu hw (a := ⟨a, ha₀, had⟩)
    (liftsClass_of_aug_eq h ⟨_, hu⟩ ha)
  let f : (PointModels.singleComplex N).X (-0) ≃ₗ[differentialOperators k R] N :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).toLinearEquiv
  obtain ⟨i⟩ : Nonempty (twistedFunctions (k := k) ψ ≅ N) := by
    refine nonempty_twistedFunctions_iso (m := f m) ?_ fun D T hD => ?_
    · refine Eq.mp (congrArg Function.Bijective (funext fun r => ?_)) (f.bijective.comp hm)
      exact f.map_smul (mulOperator r) m
    · refine (f.map_smul T m).symm.trans ((congrArg f (hT D T hD)).trans ?_)
      refine (f.map_smul (mulOperator _) m).trans ?_
      exact congrArg (fun r => (mulOperator (D r) : differentialOperators k R) • f m) ha
  obtain ⟨j⟩ := nonempty_iso_classesMap (PointModels.crystalSections hQ)
    (a := ComposableArrows.mk₀ (PointModels.singleComplex N)) (b := ComposableArrows.mk₀ _)
    (nerveToHo.mapIso ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso i.symm))
  obtain ⟨j'⟩ := nonempty_iso_classesMap (restrictFiniteType k R) j
  exact ⟨θ ≪≫ j'⟩

end LanglandsStatement

end
