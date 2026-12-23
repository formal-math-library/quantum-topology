import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Cotangent.StrictDerivation

/-!
# Evaluation of strict diagrams of spaces

The evaluation of strict diagrams at simplices is the passage to functors to spaces.

## Main results

* `LanglandsSpectral.curry_diagramsToSpaces`
-/

universe u

open CategoryTheory MonoidalClosed DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  InfinityCat.FunctorNerve

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- Evaluation of strict diagrams is their passage to functors to spaces. -/
theorem curry_diagramsToSpaces (C : Type) [Category.{u} C] :
    curry (diagramsToSpaces C) = kanPresheaves C := by
  rw [kanPresheaves, ofFunctorNerve, ← curry_natural_right]
  refine congrArg curry ?_
  ext d p
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b g => heq_of_eq ?_
  exact ((((p.2 : ComposableArrows (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) d.unop.len).map
    ((CoherentNerve.down.{u} d.unop.len).map g))).naturality _)

end SatakeTheory.RankOne.LanglandsSpectral
