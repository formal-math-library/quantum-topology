import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.InvolutionBase
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.LetterCells

/-!
# The gauges are coherent

The exchange of two inserted units twice cancels as the syllepsis does: both sides are values of
classes of paragraphs without letters, and parallel such classes are equal. So every coevaluation
gives coherent gauges.

## Main results

* `isCompatible_unitsSquare_twice`.
* `gaugeCoherent`: the gauges are coherent.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory SymmetricMonoidalComputad BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

set_option maxHeartbeats 1000000 in
-- The value of the class unfolds to the cells at units.
/-- The exchange of two inserted units done twice is the cancellation of exchanges. -/
theorem isCompatible_unitsSquare_twice :
    IsCompatible (unitsSquare (M := M) (.comp (.swap () () []) (.swap () () [])))
      (unitsSquare (M := M) (.id [(), ()])) (Iso.refl _)
      ((SwapMove.involution () () []).eval fun _ => (unit : M)) := by
  let W := LetterWords (M := M) fun x : Empty => nomatch x
  have h : IsCompatible (unitsSquare (M := W) (.comp (.swap () () []) (.swap () () [])))
      (unitsSquare (M := W) (.id [(), ()])) (Iso.refl _)
      ((SwapMove.involution () () []).eval fun _ => (unit : W)) :=
    LetterWords.hom₂_eq _ _
  have h' := congrArg ModelWords.value h
  refine Eq.mp ?_ h'
  rfl

variable {O : Type o} {obj : O → M} {a b : O}

/-- The gauges are coherent. -/
theorem gaugeCoherent (c : unit ⟶ tensorObj (obj a) (obj b)) : GaugeCoherent obj c :=
  gaugeCoherent_of_units c isCompatible_unitsSquare_twice

end Canon.SymmetricMonoidalBicategoryData
