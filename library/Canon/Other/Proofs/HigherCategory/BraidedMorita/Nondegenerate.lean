import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Non-degeneracy of cocomplete braided tensor categories

For the ind-completion of a braided fusion category the objects of the fusion category are the
compact objects, and non-degeneracy is the triviality of their Müger centre.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

/-- A braided tensor category is non-degenerate when each compact object whose double braiding
with every compact object is the identity is a finite direct sum, possibly empty, of copies of the
unit. For the ind-completion of a braided fusion category this is the triviality of the Müger
centre of that category.


-/
def BraidedTensorCat.IsNondegenerate (A : BraidedTensorCat.{w, v, u} k) : Prop :=
  ∀ X : A.carrier, IsFinitelyPresentable.{v} X →
    centralizer (C := A.carrier) (fun Y => IsFinitelyPresentable.{v} Y) X →
      ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ A.carrier),
        Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

end Canon
