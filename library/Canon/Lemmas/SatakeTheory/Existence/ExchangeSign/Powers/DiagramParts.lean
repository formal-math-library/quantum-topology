import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SignDiagrams
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.SignParts

/-!
# Chains over parts that go to a sign diagram

The generators of a diagram of the sign of an exchange extend to all parts of operators between
steps.  So the chains over the parts of two steps go to those of the diagram.

## Main definitions

* `SatakeTheory.SignDiagram.Parts`: the maps to the diagram.

## Main results

* `SatakeTheory.SpacedSteps.SignGenerators.exists_parts`: these maps for chains from generators.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.RunGenerators

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}

/-- Chains over the parts of operators between steps that go to those of a sign diagram. -/
structure SignDiagram.Parts (D : SignDiagram k H X d)
    (K : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X) where
  isMapOver {x y : StepsPart.{u + 1}} (e : x ⟶ y) :
    IsMapOverParts e.operation (𝟙 D.point) (K.map e)
  /-- The steps. -/
  step (b : Fin 2) : K.obj (StepsPart.step b) ⟶ D.atPoint.step b
  /-- Their convolution. -/
  pair : K.obj StepsPart.pair ⟶ D.convolved
  isMapOver_step (b : Fin 2) : IsMapOverParts (𝟙 (partAt (𝟙 (steps 2)) b)) (𝟙 D.point) (step b)
  isMapOver_pair : IsMapOverParts (𝟙 (partAt (convolveSteps 1) (0 : Fin 1))) (𝟙 D.point) pair
  step_swap (b : Fin 2) :
    step b ≫ D.swapStep b = K.map (StepsPart.swap b) ≫ step (Equiv.swap 0 1 b)
  pair_toStep (b : Fin 2) : pair ≫ D.convolvedToJoin 0 ≫ D.atPoint.toStep 0 b =
    K.map (StepsPart.toStep StepsPart.pair (a := b) rfl) ≫ step b

end

namespace SpacedSteps.SignGenerators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] {hH : HopfAlgebra.IsReductive k H}
  {T : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {L : Type u} [Field L] [CharZero L] [Algebra k L]
  {p : ChartedPoint (CommAlgCat.of k L) X} {D : Derivation k L L} {hD : D p.value = 1} {m : ℤ}

/-- **Chains over all parts** go to the diagram. -/
theorem exists_parts (G : SignGenerators p T l (isPair_discLift hD) (discLift_eval D)
      (discRestrict k L) (isUnit_discLift hD) m) (hm : (2 : ℤ) ∣ m - l T.twoRho)
    (hG : ∀ a, IsJoinedToId (RunGenerators.hom hH (G.apart.turn a))) :
    ∃ (g : ∀ x : StepsPart.{u + 1}, RunGenerators (StepsPart.chain p T l x))
      (hg : ∀ {x y} (e : x ⟶ y), IsKept (g x) (g y) (StepsPart.chainMap p T l e)),
        Nonempty ((G.discDiagram (hD := hD) hm hG).Parts (StepsPart.rooted hH hg)) := by
  obtain ⟨g, hg, hs, hc⟩ := StepsPart.exists_signParts hH G
  refine ⟨g, hg, ⟨?_⟩⟩
  exact {
    isMapOver e := isMapOverParts_hom hH (hg e).scalars
    step b := RunGenerators.hom hH (hs b).scalars
    pair := RunGenerators.hom hH hc.scalars
    isMapOver_step b := isMapOverParts_hom hH (hs b).scalars
    isMapOver_pair := isMapOverParts_hom hH hc.scalars
    step_swap b := hom_comp_of_isKept hH _ _ _ _ (StepsPart.placedStep_swap p T l b)
    pair_toStep b := by
      refine (congrArg (_ ≫ ·) (hom_comp_hom hH _ _)).trans ((hom_comp_hom hH _ _).trans
        (Eq.trans ?_ (hom_comp_hom hH _ _).symm))
      refine hom_congr hH (StepsPart.placedPair_toStep p T l b) _ _ fun D => ?_
      simp only [Scalars.comp_scalar, scalarsOf_scalar, map_one, mul_one] }

end SpacedSteps.SignGenerators

end SatakeTheory
