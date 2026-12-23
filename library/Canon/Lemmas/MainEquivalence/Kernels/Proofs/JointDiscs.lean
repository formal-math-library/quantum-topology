import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledArrow
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairOperations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedDiscs

/-!
# The discs of chains by which colours of a join act in turn

Let the colours of a join act on the module in turn.  The modifications of the bundles of a chain
near the points of the colours are a chain on discs over the join.

## Main definitions and results

* `SatakeTheory.MainEquivalence.joinDisc`: the chains on discs over a join.
* `SatakeTheory.MainEquivalence.IsJointDisc`: the discs of chains, with
  `SatakeTheory.MainEquivalence.exists_isJointDisc`.
* `SatakeTheory.MainEquivalence.actionDisc`: the discs of chains by which one colour acts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands SSet LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y : FactorisationOperad.{u + 1}} {t s : ℕ} (f : Y ⟶ (heckeObject.{u + 1} t).points)
  (e : Fin (t + 1) → Fin s)

/-- The chains on discs over a join. -/
abbrev joinDisc : ClassicalPrestack k := localFibre hL ⟨Y, (heckeObject t).points, f, (0 : Fin 1)⟩

/-- **The discs of the chains by which the colours of a join act in turn.** -/
def IsJointDisc (ψ : (rootedCurveFibre L (jointAction f e)).toBasedCategory ⥤ᵇ
    (joinDisc hL f).toBasedCategory) : Prop :=
  NatOver (hfac := existsUnique_factor_of_leftFibrations hG) (actedJoin f e)
    (chainInclusion hG (jointAction f e))
    (ψ.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (joinColour f s)))

/-- They exist. -/
theorem exists_isJointDisc : ∃ ψ, IsJointDisc hG hL f e ψ := by
  obtain ⟨ψ, hψ⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := joinColour f s)
    ((chainInclusion hG (jointAction f e)).comp (operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
      (actedJoin f e)))
  exact ⟨ψ, ((NatOver.transport (chainInclusion hG (jointAction f e)) (actedJoin f e)).comp
    hψ.symm).congr (Category.comp_id _)⟩

/-- The disc of a chain by which one colour acts. -/
abbrev actionDisc : (labelsActionFibre L e).toBasedCategory ⥤ᵇ (labelsDisc hL t).toBasedCategory :=
  (labelsChainColour hG e).comp (labelsDiscChain hL hG t s)

end SatakeTheory.MainEquivalence

end
