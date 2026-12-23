/-
The categorical groups of a 2-subgroup of the Brauer–Picard 2-group are its truncations.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.PresentationTransport
import Canon.Lemmas.TensorCat.Picard.PresentationExists

/-!
# The categorical groups of a 2-subgroup are its truncations

The truncation of a 2-subgroup `S` of the Brauer–Picard 2-group has the objects of `S`, the classes
of the equivalences of `S` up to isomorphism as morphisms, and the product of `S`.  A monoidal
category is presented as the categorical group of `S` exactly when it is monoidally equivalent to
this truncation.

* `TensorCat.BimodClass.nonempty_groupPresentation_iff`
-/

namespace TensorCat.BimodClass

open CategoryTheory

universe u t v₁ u₁

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}
  (S : BimodClass.{u, u, u + 1, t} k C)

/-- **The categorical groups of a 2-subgroup are its truncations**, up to monoidal equivalence. -/
theorem nonempty_groupPresentation_iff (P : Type u₁) [Category.{v₁} P] [MonoidalCategory P] :
    Nonempty (S.GroupPresentation P) ↔
      ∃ e : P ≌ S.Truncation, Nonempty e.functor.Monoidal :=
  ⟨fun ⟨pres⟩ => pres.exists_monoidalEquivalence S.truncationPresentation, fun ⟨e, ⟨_⟩⟩ =>
    ⟨FurtherTheory.PresentationTransport.transport S.truncationPresentation e.functor⟩⟩

end TensorCat.BimodClass
