import Canon.Lemmas.Links3.Proofs.TensorCat.PointedTwist
import Canon.Lemmas.Links3.Proofs.TensorCat.Rank
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Other.Proofs.Lemmas.Category.PointedBraided
import Canon.Published3.TensorCat.GradedLineClass

/-!
# The classes of graded lines

Some proofs work with a category `Canon.PointedBraided β` of graded vector spaces that is equivalent
to the official one. The equivalence takes the official class of the graded line in a degree to the
class that the proofs use.

## Main result

* `Published3.Links.PointedBraided.map_gradedLineClass`.
-/

universe v u

open CategoryTheory groupCohomology

namespace Published3.Links.PointedBraided

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- **The class of the line in degree `g`.** -/
theorem map_gradedLineClass (g : A) :
    TensorCat.SimpleClass.map (comparison β)
      (gradedLineClass k (mulAbelianCocycles₃.toCocycle (abelianCocycle β)) g) =
      CategoryRank.simpleClassEquiv _ (Canon.PointedBraided.simpleClass β g) :=
  TensorCat.SimpleClass.map_mk_eq _ _ _ (nonempty_single_iso β g).some.symm

end Published3.Links.PointedBraided
