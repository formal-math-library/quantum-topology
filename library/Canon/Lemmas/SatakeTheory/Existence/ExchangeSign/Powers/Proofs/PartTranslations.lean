import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.Proofs.TranslationDiagram
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartChains

/-!
# Chains over parts as translation chains

The chains that a cocharacter glues at the steps of a convolution, placed at one point of a chart,
are translation chains, and that at one step is the translation point.  One coordinate serves for
all of them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.StepsPart.exists_coordinate`: the coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {K : CommAlgCat.{u} k}
  (p : ChartedPoint K X) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- **Chains over the parts of convolutions are translation chains** at one coordinate. -/
theorem StepsPart.exists_coordinate :
    ∃ v : (functionsFunctor.obj ((Translations.offNode (Translations.isHecke_outputPart 1)).disc
        fun _ => testHom (𝟙 K) ≫ p.point) : Type u)ˣ, Translations.IsCoordinate v ∧
      (∀ (q : ℕ) (m : Fin (q + 1) → ℤ),
        ((⟨q + 1, 1, convolveSteps q, (0 : Fin 1)⟩ : StepsPart.{u + 1}).placed p.value m).chain
          p T l = (Translations.translationChain (p := q) T v fun a => m a • l).1) ∧
      chain p T l (step.{u + 1} (0 : Fin 1)) =
        (Translations.translationPoint (p := 0) T v l).1 := by
  obtain ⟨v, hv, h₁, h₂⟩ := SpacedSteps.exists_coordinate p T l (𝟙 K)
  refine ⟨v, hv, fun q m => ?_, ?_⟩
  · let x : StepsPart.{u + 1} := ⟨q + 1, 1, convolveSteps q, (0 : Fin 1)⟩
    refine (h₁ q _ (x.placed p.value m).reaches).trans (congrArg (fun c => Subtype.val
      (Translations.translationChain (p := q) T v c)) (funext fun a => congrArg (· • l) ?_))
    exact if_pos (c := x.operator.index a = some x.output) (e := 0)
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  · let x : StepsPart.{u + 1} := step (0 : Fin 1)
    refine (h₂ _ (x.placed p.value fun _ => 1).reaches).trans
      (congrArg (fun c => Subtype.val (Translations.translationPoint (p := 0) T v c)) ?_)
    exact (congrArg (· • l) (if_pos (c := x.operator.index 0 = some x.output) (e := 0) rfl)).trans
      (one_smul ℤ l)

end SatakeTheory
