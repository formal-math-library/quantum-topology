/-
Agreement of the isomorphisms between products of graded lines.
-/
import Canon.Lemmas.Links3.Proofs.TensorCat.PointedBraided
import Canon.Other.Proofs.Lemmas.Category.PointedBraided
import Canon.Published3.TensorCat.GradedLineClass

/-!
# Products of graded lines in the proofs

Some proofs work with a category of graded vector spaces braided by a bicharacter, and with an
isomorphism of the product of two lines to a line.  The functor from the official category that
keeps bases and matrices carries the official isomorphism to it.

## Main result

* `Published3.Links.GradedLineTensor.tensorSingleIso_comp`
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published3.Links.GradedLineTensor

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- The line in degree `g` is the same on both sides. -/
def lineIso (g : A) : Canon.PointedBraided.single β g ≅
    (PointedBraided.comparison β).obj (gradedLine k _ g) :=
  VecG.singleIso _ g

/-- **Products of lines.**  The isomorphism of the product of two lines to a line is the official
one. -/
theorem tensorSingleIso_comp (g h : A) :
    (Canon.PointedBraided.tensorSingleIso β g h).hom ≫ (lineIso β (g * h)).hom =
      ((lineIso β g).hom ⊗ₘ (lineIso β h).hom) ≫
        Functor.LaxMonoidal.μ (PointedBraided.comparison β) _ _ ≫
          (PointedBraided.comparison β).map (gradedLineTensor k _ g h).hom :=
  VecG.tensorδIso_comp g h

end Published3.Links.GradedLineTensor

end
