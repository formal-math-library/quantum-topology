import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon

/-!
# The full twist of a bundle of strands

The slices `twistWord s` give a bundle `s` of strands a full twist, drawn as a loop of the whole
bundle. Read in the official category `TangleB.FT` of framed tangles, the drawing is the official
twist. For one strand it is the class of the straight ribbon with one full turn,
`FramedTangleB.fullTwist`.

## Main results

* `Published3.Links.BundleTwist.eval_twistWord`
* `Published3.Links.BundleTwist.isClassOf_eval_twistWord`
-/

open CategoryTheory MonoidalCategory TangleB

namespace Published3.Links.BundleTwist

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

/-- The official category of framed tangles with its twist, as a ribbon category in which diagrams
are evaluated. -/
@[reducible]
noncomputable def ribbonCategory : Canon.RibbonCategory FT :=
  TensorCat.toOtherRibbonCategory FT.twist FT.isRibbon_twist

attribute [local instance] ribbonCategory

/-- **Twists of bundles.** Let the colours of the strands stand for words of directed strands. The
full twist of a bundle, drawn as a loop of the bundle, is the official twist of framed tangles at
the word that the bundle stands for. -/
theorem eval_twistWord {κ : Type} (F : κ → FT) (s : List (TangleEnd κ)) :
    SlicedTangle.eval F (noCouponMap F) ⟨twistWord s, isPath_twistWord s⟩ =
      FT.twist.hom.app (endsObject F s) :=
  evaluation_map_twist (respectsCouponMoves_noCoupon F) ⟨s⟩

/-- The full twist of one downward strand, drawn as a curl, is the class of the straight ribbon with
one full turn. -/
theorem isClassOf_eval_twistWord :
    FramedHom.IsClassOf (v := [true]) (w := [true])
      (SlicedTangle.eval (fun _ : Unit => FT.of [false]) (noCouponMap _)
        ⟨twistWord [((), false)], isPath_twistWord _⟩) FramedTangleB.fullTwist := by
  rw [eval_twistWord]
  exact ⟨_, FT.twistHom_singleton true⟩

end Published3.Links.BundleTwist
