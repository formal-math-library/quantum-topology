import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses

/-!
# The class of the sheaf of a colour on discs

A half-twisted sheaf of correspondences over a colour gives a sheaf on the discs of the colour.  Its
class is that of the crystal of the sheaf in the factorisation structure.

## Main results

* `SatakeTheory.MainEquivalence.sheafClass_labelsDiscSheaf`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.ModuleFibre SatakeTheory.LocalHecke SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)] {n : ℕ}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- **The class of the sheaf of a colour on discs** is that of its crystal. -/
theorem sheafClass_labelsDiscSheaf {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1 = ⟨_, v₀, hv₀⟩) (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour n)) :
    sheafClass (labelsDiscSheaf hL hv₀) =
      pullbackClass (chainsIso hL (colourIdentity (FactorisationOperad.single (heckeColour.{u} n))
        (alone (heckeColour.{u} n)))).hom (crystalClass hL hx (alone (heckeColour.{u} n))) := by
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have e := objectClass_section (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hv₀ (M := M) hM hx
    (alone (heckeColour.{u} n))
  have e' := sheafClass_fibreSheaf_positionPart (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hv₀ (alone (heckeColour.{u} n)) (leaves_singlePart _)
  have h : HeckeAction.fibreSheaf (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hv₀ (colourPart.{u} n) (leaves_singlePart _) =
        labelsDiscSheaf hL hv₀ :=
    HeckeAction.sheaf_ext ((Hecke.sectionMap_pulledSheaf hv₀ _ _ _ _).trans
      (sectionMap_labelsDiscSheaf hL hv₀).symm)
  exact (congrArg sheafClass h).symm.trans (e'.trans (congrArg (pullbackClass _) e.symm))

end SatakeTheory.MainEquivalence

end
