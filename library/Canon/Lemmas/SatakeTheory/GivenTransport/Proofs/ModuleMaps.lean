import Canon.Lemmas.SatakeTheory.GivenTransport.Inputs
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.TransportedFibreMap
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.Relabelling

/-!
# Maps of the dg points over an operation that agree after transport to its start or end

A functor from the chains on the curve over a map of tuples that is, up to a transformation, a
functor of their parts at the start gives a map of dg points that is transport to the start followed
by the map of the latter.  The same holds at the end.

## Main results

* `SatakeTheory.ModuleFibre.isTransportedMap_toStart`, `SatakeTheory.ModuleFibre.isTransportedMap_toEnd`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {T : ClassicalPrestack k}

/-- A transformation of functors of chains on the curve gives one of functors of all chains. -/
def chainTransformation {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)
    {Ψ : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ T.toBasedCategory}
    {Φ : (rootedCurveFibre L σ).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (α : Ψ ⟶ (rootedCurveTransport L o).comp Φ) : (chainProjection hG ρ).comp Ψ ⟶
      (chainTransport hG o).comp ((chainProjection hG σ).comp Φ) :=
  BasedCategory.whiskerLeft (chainProjection hG ρ) α ≫
    BasedCategory.whiskerRight (projectionTransport hG o) Φ

variable {Y Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z}
  {Ψ : (rootedCurveFibre L (mapOperation f)).toBasedCategory ⥤ᵇ T.toBasedCategory}

/-- **Functors that agree at the end** give maps of dg points that agree after transport. -/
theorem isTransportedMap_toEnd
    {Φ : (rootedCurveFibre L (identityOperation Z)).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (α : Ψ ⟶ (rootedCurveTransport L (toEnd f)).comp Φ) :
    IsTransportedMap (globalAlgebras χ hχ)
      (pushHom (π := HeckeActionOperad.toFinPtd.{u + 1}) (σ := ComposableArrows.mk₁ f)
        (ModuleOperation.modulePosition Z))
      (Prestack.dgPoints.algebra T.deRham) (operationMap hG Ψ) (operationMap hG Φ) :=
  LocalHecke.isTransportedMap_fibreMap (hfac := existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
    (pushHom (π := HeckeActionOperad.toFinPtd.{u + 1}) (σ := ComposableArrows.mk₁ f)
      (ModuleOperation.modulePosition Z)) (chainTransformation hG (toEnd f) α)

/-- **Functors that agree at the start** give maps of dg points that agree after transport. -/
theorem isTransportedMap_toStart
    {Φ : (rootedCurveFibre L (identityOperation Y)).toBasedCategory ⥤ᵇ T.toBasedCategory}
    (α : Ψ ⟶ (rootedCurveTransport L (toStart f)).comp Φ) :
    IsTransportedMap (globalAlgebras χ hχ)
      (toInput (π := HeckeActionOperad.toFinPtd.{u + 1})
        (ModuleOperation.positionsMap_modulePosition f))
      (Prestack.dgPoints.algebra T.deRham) (operationMap hG Ψ) (operationMap hG Φ) :=
  LocalHecke.isTransportedMap_fibreMap (hfac := existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints hG)
    (toInput (π := HeckeActionOperad.toFinPtd.{u + 1})
      (ModuleOperation.positionsMap_modulePosition f)) (chainTransformation hG (toStart f) α)

end SatakeTheory.ModuleFibre
end
