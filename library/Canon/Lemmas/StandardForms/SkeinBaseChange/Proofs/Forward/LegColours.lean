/-
Loose data have their ribbons attached to their coupons.
-/
import Canon.Bridge.Proofs.CGP.Graph.Transition
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.StandardForms.SkeinBaseChange.LegColours

/-!
# Attached ribbons of loose data

## Main results

* `StandardForms.SkeinBaseChange.hasLegs_of_isLoose`: loose data satisfy the hypothesis under
  which the colours and directions at a coupon are seen in the manifold.
-/

open CategoryTheory MonoidalCategory RibbonGraphB LatticeConjectures.Skein

universe v u

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Loose data have their ribbons attached. -/
theorem hasLegs_of_isLoose {S : Shape C} (h : S.IsLoose) : HasLegs S :=
  ⟨h.strand_contDiff, h.framing_independent, h.plaque_contDiff, h.strand_injective,
    h.plaque_injective, h.strand_plaque, h.legs_attached⟩

end StandardForms.SkeinBaseChange
