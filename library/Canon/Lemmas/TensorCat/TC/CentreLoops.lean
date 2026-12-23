/-
The braided categories of double endomorphisms in a presentation of the 3-category of finite tensor
categories.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.TVBoundary
import Canon.Lemmas.FurtherNotions.LoopBraiding.Grids

/-!
# Presentations determine the braidings

In every presentation of the 3-category of finite tensor categories over the complex numbers the
endomorphisms of the identity of a multifusion category form its Drinfeld centre, as a braided
monoidal category: `TensorCat.LabelComparison.nonempty_loopComparisons`.
-/

open CategoryTheory HigherCat HigherFusion
open FurtherTheory.FusionLoops.HigherFusion (hasLabelFunctor exists_loopComparisons_centre_of_labels)

namespace TensorCat.LabelComparison

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- In every presentation of the 3-category of finite tensor categories over the complex numbers the
endomorphisms of the identity of a multifusion category `C` form the Drinfeld centre of `C`, with
its associator and its braiding. -/
theorem nonempty_loopComparisons (P : TCPresentation ℂ A) (C : FinTensorCat ℂ)
    [IsMultifusion ℂ C.carrier] :
    Nonempty (LoopComparisons _ (P.obj C) (DrinfeldCenter C.carrier)) := by
  obtain ⟨c, -⟩ := exists_loopComparisons_centre_of_labels P C fun c => hasLabelFunctor P C c
  exact ⟨c.toLoopComparisons P.complete⟩

end TensorCat.LabelComparison
