/-
Contact classes and fundamental classes over the field with two elements.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTheory
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.ClassReadings
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusGenerator
import Canon.StatementNotions.ContactElement

/-!
# Contact classes over the field with two elements

In the theory of classes over the field with two elements the class of a contact structure is its
contact element, and a fundamental class is a homogeneous class that goes to a generator of the plus
group.

## Main definition

* `RefinedNotions.hatContacts`: the theory of classes with contact classes.
-/

noncomputable section

open FloerAnalysis Manifold3 FurtherProofs.ContactClass StatementNotions
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped DirectSum

namespace RefinedNotions

open scoped Classical in
/-- **The theory of contact classes over the field with two elements**, and of fundamental
classes. -/
def hatContacts : ContactClasses where
  toClassTheory := hatClasses
  IsFundamental {Y s} a := ∃ (n : FloerVertex Y .hat s) (x : n.floerGroup),
    IsPlusGenerator n.path (n.diagram.spinGenerators s) x ∧ FloerLimit.of n x = a
  IsContact {X} α s c := IsContactSpinClass X.orientation α s ∧
    IsContactElement X α (DirectSum.of (FloerLimit (reversed X) .hat) s c)

end RefinedNotions

end
