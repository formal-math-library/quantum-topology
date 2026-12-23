import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Formal direct sums and summands of 1-arrows

For two objects of a presented linear 2-category, the category of 1-arrows between them with
formal finite direct sums and direct summands adjoined.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

/-- The category of 1-arrows from `lam` to `mu` of the additive idempotent completion of a
presented graded 2-category: the idempotent completion of the category of formal finite direct
sums of shifted paths.



-/
abbrev Completion (S : TwoPresentation.{w} k L X Γ) (lam mu : X) :=
  Karoubi (Mat_ (S.ShiftedPath lam mu))

variable {lam mu : X}

/-- The hom categories of the completion are categories of summands of formal sums. -/
instance Completion.category : Category (Completion S lam mu) :=
  inferInstance

attribute [local instance] CategoryTheory.Mat_.linear karoubiLinear

/-- Scalars act on the 2-arrows of the completion entry by entry. -/
instance Completion.linear : Linear k (Completion S lam mu) :=
  inferInstance

/-- The image of a shifted path in the completion. -/
def Completion.of (M : S.ShiftedPath lam mu) : Completion S lam mu :=
  (toKaroubi _).obj ((Mat_.embedding _).obj M)

end TwoPresentation

end Canon
