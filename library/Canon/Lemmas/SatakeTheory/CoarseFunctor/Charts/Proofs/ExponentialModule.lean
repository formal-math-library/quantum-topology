import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.FunctionFrames
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistExponential
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# The module of the exponential crystal

A function `t` on a smooth affine scheme pulls the exponential crystal back to the functions with
the connection `d + dt`.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_exponentialModule`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet Simplicial InfinityCat
open LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (ClassicalPoint.isEquivalence_restrict_schemeDeRham
  PointModels.singleComplex)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **The module of the exponential crystal** at a function. -/
theorem exists_exponentialModule (he : IsExponentialDModule e) {n : ℕ} {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] (c : CoordinateSystem k R (Fin n)) (t : R) :
    ∃ (E : ModuleCat.{u} (differentialOperators k R)) (g : E),
      Nonempty ((crystal k R).obj ((singleFunctor _ 0).obj E) ≅
        hoObj ((pointRestriction (affineLine k) (affineLine.point k (.of k R) t)).app _ e)) ∧
      (∀ x : E, ∃! r : R, mulOperator (k := k) r • g = x) ∧
      ∀ j, c.derivOperator j • g = mulOperator (k := k) (c.deriv j t) • g := by
  let X := (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k R))
  obtain ⟨σ, _, _, _, _⟩ := c.exists_formallyEtale
  obtain ⟨K, hK, hE⟩ := extendsCrystalSections_crystal k R c
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  obtain ⟨N, -, ⟨i⟩⟩ := exists_finite_single_iso_schemeDeRham (σ := σ) (𝟙 X)
    (isEquivalence_toAnimated k) hK hE
    (x := (pointRestriction (affineLine k) (affineLine.point k (.of k R) t)).app _ e)
    fun d => Prestack.nonempty_iso_value_structureSheaf_of_isFrame d fun M hM j =>
      he.exists_isFrame_pullback _ d M hM j
  obtain ⟨ψ⟩ := hE
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have Ej : InfinityCat.IsEquivalence (restrictSchemeDeRham (R := R) (𝟙 X)) :=
    isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (whiskerRight_schemeDeRhamPoints_algebra _)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham _ (isEquivalence_toAnimated k))
  have := Ej.2.1
  obtain ⟨φ⟩ := nonempty_iso_classesMap (restrictSchemeDeRham (R := R) (𝟙 X)) (i ≪≫
    (crystal k R).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app N) ≪≫
      ψ.app (PointModels.singleComplex N))
  obtain ⟨χ⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hK
    (ComposableArrows.mk₀ (PointModels.singleComplex N))
  obtain ⟨g, hg, hD⟩ := exists_generator t (φ ≪≫ χ) he
  exact ⟨N, g, ⟨i.symm⟩, hg, fun j => hD (c.deriv j) (c.derivOperator j) fun _ => rfl⟩

end SatakeTheory.CoarseFunctor.Joint

end
