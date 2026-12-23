import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour

/-!
# The discs of chains over the Hecke map

A chain over the Hecke map has a modification on the disc around the points of its colour.

## Main definitions

* `SatakeTheory.CoarseFunctor.ofDiscs`: the chains on discs, as chains over the identity of the
  colour.
* `SatakeTheory.CoarseFunctor.heckeDisc`: the disc of a chain over the Hecke map.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SSet LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The chains on discs, as chains over the identity of the colour. -/
abbrev ofDiscs : (discFibre hL).toBasedCategory ⥤ᵇ
    (chainPrestack χ hχ hG (LanglandsTheory.colourIdentity.{u} 0).whole).toBasedCategory :=
  Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (LanglandsTheory.colourIdentity.{u} 0)

/-- The disc of a chain over the Hecke map. -/
theorem exists_heckeDisc :
    ∃ δ : (chainPrestack χ hχ hG (actedOperation.{u} 0)).toBasedCategory ⥤ᵇ
      (discFibre hL).toBasedCategory,
      NatOver (hfac := existsUnique_factor_of_leftFibrations hG) actedToColour
        (BasedFunctor.id _) (δ.comp (ofDiscs hG hL)) := by
  obtain ⟨φ, hφ⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := LanglandsTheory.colourIdentity.{u} 0)
    (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) actedToColour)
  exact ⟨φ, ((NatOver.transport (BasedFunctor.id _) actedToColour).comp hφ.symm).congr
    (Category.comp_id _)⟩

/-- **The disc of a chain over the Hecke map.** -/
def heckeDisc : (chainPrestack χ hχ hG (actedOperation.{u} 0)).toBasedCategory ⥤ᵇ
    (discFibre hL).toBasedCategory :=
  (exists_heckeDisc hG hL).choose

/-- It is the given chain, over the identity of the colour. -/
theorem natOver_heckeDisc : NatOver (hfac := existsUnique_factor_of_leftFibrations hG) actedToColour
    (BasedFunctor.id _) ((heckeDisc hG hL).comp (ofDiscs hG hL)) :=
  (exists_heckeDisc hG hL).choose_spec

end SatakeTheory.CoarseFunctor

end
