import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.GivenTransport.Proofs.PullbackCarries
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourFibre
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.TransportedFibreMap

/-!
# Transport from one colour of Hecke kind to another

Let the chains over the identities of two colours be equivalent to two prestacks, and let the chains
over an operation from the first colour to the second be equivalent to the second prestack, with a
morphism of the prestacks that commutes with passing to the input.  Then transport of half-twisted
sheaves along the operation is pullback of crystals along this morphism.

## Main results

* `SatakeTheory.LocalHecke.carries_colourToFibre`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

section Value

variable {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, r = s)
  {Z : ClassicalPrestack k}
  (Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ Z.toBasedCategory)
  {K : SSet.{u + 1}} (M : K ⟶ (Prestack.QCoh Z.deRham : SSet.{u + 1}))

/-- The value at the colour of the sections given by crystals. -/
def colourPositionValue : PositionValue (ω := localOperations k H X) (β := localAlgebras k H X)
    (p := moduleFamilyProj k) (M ≫ aloneSections hL hY Φ) r where
  space := Prestack.dgPoints Z.deRham
  base := Prestack.dgPoints.algebra Z.deRham
  map := localMap hL Φ
  map_base := fibreMap_algebra _ _ Φ
  sections := M
  valueAt_eq := (Category.assoc _ _ _).trans (congrArg (M ≫ ·) (aloneSections_colourValue hL hY Φ))

end Value

variable {Y Z : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} {s : Fin Z.index.card}
  (hY : ∀ i, r = i) (hZ : ∀ i, s = i) {f : Y ⟶ Z}
  (hf : positionMap FactorisationOperad.toFinPtd f r = some s)

/-- The map from an operation to the identity of its input. -/
abbrev toInputIdentity : (⟨Y, Z, f, s⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Y r :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).map (toInput hf)

variable (f s) in
/-- The map from an operation to the identity of its output. -/
abbrev toOutputIdentity : (⟨Y, Z, f, s⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Z s :=
  (SubOperation.toOperation (ComposableArrows.mk₁ f)).map
    (pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) s)

/-- Transport of chains along a map of operations. -/
abbrev localTransport {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
    (localFibre hL ρ).toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory :=
  operationTransport (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) o

variable {A B : ClassicalPrestack k}
  {Φ : (localFibre hL (colourIdentity Y r)).toBasedCategory ⥤ᵇ A.toBasedCategory}
  (hΦ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ R)).IsEquivalence)
  {Φ' : (localFibre hL (colourIdentity Z s)).toBasedCategory ⥤ᵇ B.toBasedCategory}
  (hΦ' : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Φ' R)).IsEquivalence)
  {Ψ : (localFibre hL ⟨Y, Z, f, s⟩).toBasedCategory ⥤ᵇ B.toBasedCategory}
  (hΨ : ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq Ψ R)).IsEquivalence)
  {F : B.toBasedCategory ⥤ᵇ A.toBasedCategory}
  (α : Ψ.comp F ⟶ (localTransport hL (toInputIdentity hf)).comp Φ)
  (β : Ψ ⟶ (localTransport hL (toOutputIdentity s f)).comp Φ')
  (hr : (Y.colour r).isHecke = true) (γ : A.baseCenter) (hγ : γ * γ = 1)
  (h : ∀ P, Φ.map ((colourCentre hL hr).1.app P) = γ.1.app (Φ.obj P))
  (hs : (Z.colour s).isHecke = true) (δ : B.baseCenter) (hδ : δ * δ = 1)
  (h' : ∀ P, Φ'.map ((colourCentre hL hs).1.app P) = δ.1.app (Φ'.obj P))

include hΨ α β

/-- **Transport between colours is pullback of crystals** along a morphism of the prestacks to which
the chains are equivalent. -/
theorem carries_colourToFibre (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    {K : SSet.{u + 1}}
    {M : K ⟶ (Prestack.negatedSheaves A.deRham (automorphismLoops γ.1.app) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.negatedSheaves B.deRham (automorphismLoops δ.1.app) : SSet.{u + 1})}
    (e : AreNaturallyEquivalent (M ≫ (Prestack.negatedSheaves _ _).ι ≫
      ClassicalPrestack.dmodPullback F) (N ≫ (Prestack.negatedSheaves _ _).ι)) :
    Carries (automorphicFamily.proj k H X) f (M ≫ colourToFibre hL hY hΦ hr γ hγ h)
      (N ≫ colourToFibre hL hZ hΦ' hs δ hδ h') := by
  have hp := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have hin := isTransportedMap_fibreMap (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (σ := ComposableArrows.mk₁ f)
    (toInput (π := FactorisationOperad.toFinPtd) (f := f) hf) α
  have hout := isTransportedMap_fibreMap (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (σ := ComposableArrows.mk₁ f)
    (pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) s) β
  exact carries_of_pullback (ω := localOperations k H X) (β := localAlgebras k H X)
    (leftFibrations_localOperations hL) (P := halfTwistedObjects k H X) rfl hA (c := s)
    (fun i => (hZ i).symm) (i := r) (fun i => ⟨fun _ => (hY i).symm, fun e => e ▸ hf⟩)
    (a' := (M ≫ (Prestack.negatedSheaves _ _).ι) ≫ aloneSections hL hY Φ) rfl
    (colourPositionValue hL hY Φ _)
    (b' := (N ≫ (Prestack.negatedSheaves _ _).ι) ≫ aloneSections hL hZ Φ') rfl
    (colourPositionValue hL hZ Φ' _) (descends_fibreMap _ _ Φ' hp hΦ') (J := localMap hL Ψ)
    (fibreMap_algebra _ _ Ψ) (descends_fibreMap _ _ Ψ hp hΨ)
    (g := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F))
    (Prestack.dgPointsMap_algebra _) hin hout
    (congrArg (((M ≫ (Prestack.negatedSheaves _ _).ι) ≫ (Prestack.QCoh A.deRham).ι) ≫ ·)
      (LanglandsTheory.sectionsPullback_dgPointsMap (ClassicalPrestack.deRhamMap F)).symm) e

end SatakeTheory.LocalHecke

end
