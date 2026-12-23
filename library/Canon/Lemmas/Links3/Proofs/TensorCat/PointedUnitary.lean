import Canon.Lemmas.Links3.Proofs.TensorCat.PointedBraided
import Canon.Other.Proofs.Lemmas.Category.Pointed.Unitary
import Canon.Published3.TensorCat.VecGDagger

/-!
# Adjoints in the pointed braided category of a bicharacter

The equivalence from the official category of graded vector spaces to that of the proofs keeps
matrices, and on both sides the adjoint of a morphism has the conjugate transpose as its matrix.

## Main results

* `map_dagger`: the equivalence takes adjoints to adjoints.
-/

open CategoryTheory groupCohomology

namespace Published3.Links.PointedBraided

universe u

/-- **The equivalence takes adjoints to adjoints.** -/
theorem map_dagger {A : Type u} [CommGroup A] [Finite A] (β : A →* A →* ℂˣ) {X Y : Official β}
    (f : X ⟶ Y) :
    (comparison β).map
        ((vecGDagger (mulAbelianCocycles₃.toCocycle (abelianCocycle β))).dagger f) =
      (Canon.PointedBraided.unitaryStructure β).dagger ((comparison β).map f) :=
  rfl

end Published3.Links.PointedBraided
