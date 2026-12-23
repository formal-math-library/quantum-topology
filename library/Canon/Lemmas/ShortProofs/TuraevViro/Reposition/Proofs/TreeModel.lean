/-
The squeeze of a seam and the absorption of the cylinder have the same class.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamedModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem

/-!
# The class of the squeeze of a seam

The cylinder at a seam of the chosen pieces is absorbed by some isomorphism of the class of the
right unitor; the squeeze along the outgoing collar has the same class.

## Main results

* `Pieces.ofDiffeo_seamedDiffeo`: the two classes agree.
-/

open CategoryTheory BordismB Oriented Oriented.CobBicat
open BordismPresentation.Surfaces (circles)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- **The squeeze of a seam has the class of its absorption.** -/
theorem ofDiffeo_seamedDiffeo {a b c : FreeMonoidalCategory PUnit.{1}}
    (f : BordismB (circles a) (circles b)) (g : BordismB (circles b) (circles c)) :
    TwoBordism.Class.ofDiffeo (seamedDiffeo f g) =
      TwoBordism.Class.ofDiffeo (seamDiffeo f g) := by
  have h : TwoBordism.Class.ofDiffeo (exists_rightUnitorDiffeo f).choose =
      TwoBordism.Class.ofDiffeo (rightUnitDiffeo f 1 one_pos) :=
    (exists_rightUnitorDiffeo f).choose_spec.trans (rightUnitor_hom_eq f)
  rw [seamDiffeo, seamedDiffeo, ← TwoBordism.Class.hglue_ofDiffeo,
    ← TwoBordism.Class.hglue_ofDiffeo]
  exact congrArg (fun e => TwoBordism.Class.hglue e _) h.symm

end ShortProofs.TuraevViroExtended.Pieces

end
