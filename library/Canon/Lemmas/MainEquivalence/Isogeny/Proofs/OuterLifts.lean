import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Chains whose image lifts along an isogeny

An isogeny of groups maps the chains of modifications over an operation of the first group to those
of the second, compatibly with images along maps of operations.  So it factors through the chains of
the second group with a lift of their image to the first.

## Main definitions

* `MainEquivalence.localFibreMap`: the map of chains over one operation.
* `MainEquivalence.localTransportAlong`: its comparison with images.
* `MainEquivalence.outerLifts`: chains with a lift of their image.
* `MainEquivalence.toOuterLifts`: the map of the chains of the first group to them.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))

/-- **The chains over an operation along an isogeny.** -/
abbrev localFibreMap (ρ : FactorisationOperation.{u + 1}) :
    (localFibre hL₁ ρ).toBasedCategory ⥤ᵇ (localFibre hL₂ ρ).toBasedCategory :=
  fibreFunctor (rootedFunctor hφ X) (𝟭 _) rfl _
    (existsUnique_factor_of_leftFibrations hL₁) _ (existsUnique_factor_of_leftFibrations hL₂) ρ

variable {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **Images of chains commute with the map along an isogeny.** -/
def localTransportAlong : (localTransport hL₁ o).comp (localFibreMap hφ hL₁ hL₂ σ) ≅
    (localFibreMap hφ hL₁ hL₂ ρ).comp (localTransport hL₂ o) :=
  BasedNatIso.mkNatIso (fibreTransportIso (rootedFunctor hφ X) (𝟭 _) rfl _
      (existsUnique_factor_of_leftFibrations hL₁) _
      (existsUnique_factor_of_leftFibrations hL₂) o) fun a =>
    IsHomLift.of_fac' _ _ _ (BasedFunctor.w_obj ((localTransport hL₁ o).comp
      (localFibreMap hφ hL₁ hL₂ σ)) a) (BasedFunctor.w_obj ((localFibreMap hφ hL₁ hL₂ ρ).comp
        (localTransport hL₂ o)) a) ((map_fibreTransportIso_hom (rootedFunctor hφ X) (𝟭 _) rfl _
          (existsUnique_factor_of_leftFibrations hL₁) _
          (existsUnique_factor_of_leftFibrations hL₂) o a).trans (by simp))

/-- The chains of the second group with a lift of their image to the first. -/
abbrev outerLifts : ClassicalPrestack k :=
  fiberProduct (localTransport hL₂ o) (localFibreMap hφ hL₁ hL₂ σ)

/-- **The map along an isogeny to the chains with a lift of their image.** -/
def toOuterLifts :
    (localFibre hL₁ ρ).toBasedCategory ⥤ᵇ (outerLifts hφ hL₁ hL₂ o).toBasedCategory :=
  pairLift (localFibreMap hφ hL₁ hL₂ ρ) (localTransport hL₁ o)
    (localTransportAlong hφ hL₁ hL₂ o).inv

end MainEquivalence
