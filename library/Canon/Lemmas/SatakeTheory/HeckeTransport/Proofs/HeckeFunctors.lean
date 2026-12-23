import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ChainGerbe
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.ActionRatio
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscMaps
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.DiscRoots
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.HeckeRatio
import Canon.Lemmas.SatakeTheory.HeckeTransport.Proofs.Transforms

/-!
# The Hecke functors of the automorphic family

The transports of the automorphic family along the Hecke operations are the Hecke functors of
half-twisted D-modules: pull back to the Hecke stack, take the tensor product with the kernel on the
local Hecke stack, and push forward.

## Main results

* `SatakeTheory.HeckeTransport.isEquivalence_heckeKernelToFibre`
* `SatakeTheory.HeckeTransport.carries_heckeMap_iff`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.LocalHecke

noncomputable section

namespace SatakeTheory.HeckeTransport

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Half-twisted D-modules on the local Hecke stack as objects of the automorphic family over a
colour of Hecke kind. -/
def heckeKernelToFibre (n : ℕ) : (halfTwisted (localHeckeLine hH X (Fin (n + 1))) : SSet.{u + 1}) ⟶
    fibre (automorphicFamily.proj k H X)
      (ComposableArrows.mk₀ (FactorisationOperad.single.{u + 1} (heckeColour n))) :=
  kernelToFibre (leftFibrations_chains hH).1 (fun R _ => isEquivalence_discGerbe hH _ n R)
    (discGerbe_map_colourCentre hH _)

/-- **These are all objects over the colour**: half-twisted D-modules on the local Hecke stack are
the fibre of the automorphic family. -/
theorem isEquivalence_heckeKernelToFibre (n : ℕ) :
    IsEquivalence (heckeKernelToFibre hH n :
      (halfTwisted (localHeckeLine hH X (Fin (n + 1))) : SSet.{u + 1}) ⟶ _) :=
  isEquivalence_colourToFibre _ eq_heckeColour (fun R _ => isEquivalence_discGerbe hH _ n R) rfl _
    gerbeCentre_mul_self (discGerbe_map_colourCentre hH _)

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}

/-- **The Hecke functors of the automorphic family are pull-push.**  Let `g` be the objects with the
colours of some half-twisted D-modules `M` on the local Hecke stack and some half-twisted D-modules
`F` on bundles.  The half-twisted D-modules `N` on bundles with `n + 1` points are the transports of
`g` along the Hecke operation exactly if they are the pull-push `h'_!(h^*F ⊗ r^*M)`.

The twists are identified by the isomorphism `φ` of `h^*L ⊗ r^*det` with `h'^*L` given by the ratios
of `L` on modifications: `SatakeTheory.HeckeTransport.exists_isRatioIso_heckeMap`. -/
theorem carries_heckeMap_iff {n : ℕ} {φ : HeckeLineIso hH L n}
    (hφ : IsRatioIso hH χ φ (CoarseFunctor.isStep_heckeMap n) (toHeckeColour.{u} n) id)
    {K : SSet.{u + 1}} {M : K ⟶ (halfTwisted (localHeckeLine hH X (Fin (n + 1))) : SSet.{u + 1})}
    {F : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (heckeObject n)) :
      SSet.{u + 1})}
    (hg : IsColoured χ hχ (M ≫ heckeKernelToFibre hH n)
      (F ≫ globalAutomorphicFamily.fromBunSheaves χ hχ) g)
    (N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1})) :
    Carries (globalAutomorphicFamily.proj χ hχ) (heckeMap n) g
        (N ≫ crystalsToFibre ((leftFibrations_chains hH).2 L χ hχ) (n + 1)) ↔
      ∃ x pr u, IsHeckeTransform L (localHeckeLine hH X (Fin (n + 1))) heckeRestriction
        (stepTuple X (actionLabels id)) φ M (F ≫ halfTwistedFst L _) N x pr u := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hG := (leftFibrations_chains hH).2 L χ hχ
  obtain ⟨Φ, _, _, hp, ⟨τ⟩⟩ := exists_chainGerbe φ (isStep_colourAction.{u} (id : Fin (n + 1) → _))
  obtain ⟨σ⟩ := nonempty_discGerbe_hom hH hL hG (hφ.colourAction hH hχ id) τ
  exact carries_heckeMap_iff_exists_isHeckeTransform hH hL hG _ _
    (fun R _ => BunPicard.isEquivalence_fibre_of_fullyFaithful Φ hp R) τ σ hg N

end SatakeTheory.HeckeTransport

end
