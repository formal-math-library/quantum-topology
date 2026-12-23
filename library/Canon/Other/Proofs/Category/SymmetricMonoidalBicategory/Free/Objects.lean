import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Computad

/-!
# Objects of the symmetric monoidal bicategory of a presentation

The objects are the bracketed words in the generating objects, with no strictification: two
bracketings of one list of generators are different objects.
-/

namespace Canon.SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

universe u

/-- The binary words in the generating objects of `P`, one point for each word. They are the
objects of the symmetric monoidal bicategory presented by `P`, and so carry its structure as
instances.


-/
structure Free (P : SymmetricMonoidalPresentation.{u}) : Type u where
  /-- The word. -/
  word : Word P.Obj

end Canon.SymmetricMonoidalPresentation
