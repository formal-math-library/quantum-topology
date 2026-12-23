import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.MainEquivalence.Isogeny.RootedGlobalChains
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# Chains on the curve with a lift of a part

Let a line on the stack of bundles of a group be the inverse image of one for a second group, along
a homomorphism.  Then the chains of modifications on the curve with roots over an operation of the
first group map to those of the second, compatibly with the parts of chains.  So they map to the
chains of the second group with a lift of a part to the first.

## Main definitions

* `MainEquivalence.curveFibreMap`: the map of chains over one operation.
* `MainEquivalence.curveTransportAlong`: its comparison with parts.
* `MainEquivalence.curveLifts`: chains with a lift of a part.
* `MainEquivalence.toCurveLifts`: the map of the chains of the first group to them.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.Tori SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

/-- **The chains on the curve over an operation along a homomorphism.** -/
abbrev curveFibreMap (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L₁ ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L₂ ρ).toBasedCategory :=
  fibreFunctor (rootedGlobalFunctor X i) (𝟭 _) rfl _ (rootedCurveBase_existsUnique_factor L₁) _
    (rootedCurveBase_existsUnique_factor L₂) ρ

variable {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **Parts of chains commute with the map along a homomorphism.** -/
def curveTransportAlong : (rootedCurveTransport L₁ o).comp (curveFibreMap i σ) ≅
    (curveFibreMap i ρ).comp (rootedCurveTransport L₂ o) :=
  BasedNatIso.mkNatIso (fibreTransportIso (rootedGlobalFunctor X i) (𝟭 _) rfl _
      (rootedCurveBase_existsUnique_factor L₁) _ (rootedCurveBase_existsUnique_factor L₂) o)
    fun a => IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj ((rootedCurveTransport L₁ o).comp
      (curveFibreMap i σ)) a) (BasedFunctor.w_obj ((curveFibreMap i ρ).comp
        (rootedCurveTransport L₂ o)) a) ((map_fibreTransportIso_hom (rootedGlobalFunctor X i) (𝟭 _)
          rfl _ (rootedCurveBase_existsUnique_factor L₁) _
          (rootedCurveBase_existsUnique_factor L₂) o a).trans (by simp))

/-- The chains of the second group with a lift of their part to the first. -/
abbrev curveLifts : ClassicalPrestack k :=
  fiberProduct (rootedCurveTransport L₂ o) (curveFibreMap i σ)

/-- **The map along a homomorphism to the chains with a lift of their part.** -/
def toCurveLifts :
    (rootedCurveFibre L₁ ρ).toBasedCategory ⥤ᵇ (curveLifts i o).toBasedCategory :=
  pairLift (curveFibreMap i ρ) (rootedCurveTransport L₁ o) (curveTransportAlong i o).inv

end MainEquivalence

end
