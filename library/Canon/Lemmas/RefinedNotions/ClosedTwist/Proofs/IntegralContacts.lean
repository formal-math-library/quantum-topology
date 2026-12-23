/-
Contact classes and fundamental classes over the integers, up to sign.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTheory
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.IntegralClasses
import Canon.StatementNotions.SignedContactElement

/-!
# Contact classes over the integers

In the theory of classes over the integers, up to sign, the class of a contact structure is that of
the distinguished generator of a contact diagram, and a fundamental class is a homogeneous class
that goes to a generator of the plus group.  Both are taken for systems of orientations with the
absolute signs.

## Main definition

* `RefinedNotions.integralContacts`: the theory of classes with contact classes.
-/

noncomputable section

open FloerAnalysis StatementNotions RefinedNotions.SignedNaturality
open scoped ENNReal

namespace RefinedNotions

/-- **The theory of contact classes over the integers**, up to sign, and of fundamental classes. -/
def integralContacts [Fact (1 ≤ (3 : ℝ≥0∞))] : ContactClasses where
  toClassTheory := integralClasses
  IsFundamental {Y s} a := ∃ (n : FloerVertex Y .hat s) (o : n.diagram.Orientations)
    (x : integralGroup n o), IsAbsoluteFor s o ∧
      n.diagram.IsHomogeneousGenerator o n.path (n.diagram.spinGenerators s) x ∧
        SignedFloerLimit.of n o x = a
  IsContact {X} α s c := ∃ (D : ContactDiagram X α s) (o : D.vertex.diagram.Orientations),
    0 < D.vertex.diagram.genus ∧ IsAbsoluteFor s o ∧ IsSignedContactElement D o c

end RefinedNotions

end

