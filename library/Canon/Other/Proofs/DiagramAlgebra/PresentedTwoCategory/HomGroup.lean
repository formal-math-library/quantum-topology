import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.IdempotentCompletion
import Canon.Other.Proofs.Category.SplitGrothendieckGroup

/-!
# The split Grothendieck group of the 1-arrows between two objects

The hom groups of the decategorification of a presented linear 2-category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

/-- The hom group from `lam` to `mu` of the decategorification: the split Grothendieck group of the
category of 1-arrows from `lam` to `mu` of the additive idempotent completion.



-/
def K0 (S : TwoPresentation.{w} k L X Γ) (lam mu : X) := SplitK0 (Completion S lam mu)

variable {lam mu : X}

instance : AddCommGroup (K0 S lam mu) :=
  by delta K0; infer_instance

namespace K0

/-- The class of a 1-arrow.


-/
def of (F : Completion S lam mu) : K0 S lam mu := SplitK0.of F

end K0

end TwoPresentation

end Canon
