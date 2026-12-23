import Canon.Lemmas.Links3.Proofs.TensorCat.PointedBraided
import Canon.Published3.TensorCat.GradedLine
import Canon.Published3.TensorCat.PointedTwist

/-!
# Lines and twists of graded vector spaces

The functor that keeps bases and matrices is a braided equivalence from the official category of the
vector spaces graded by an abelian group to that of the proofs.  It takes the official lines and the
official twist to those of the proofs.

## Main results

* `nonempty_single_iso`: the lines agree.
* `twist_eq`: the twists agree.
-/

universe v u

open CategoryTheory groupCohomology

namespace Published3.Links.PointedBraided

variable {k : Type v} [CommRing k] {A : Type u} [CommGroup A] (β : A →* A →* kˣ)

/-- **The graded lines agree.** -/
theorem nonempty_single_iso (g : A) : Nonempty (Canon.PointedBraided.single β g ≅
    (comparison β).obj (gradedLine k (mulAbelianCocycles₃.toCocycle (abelianCocycle β)) g)) :=
  ⟨VecG.singleIso _ g⟩

/-- **The twists agree.** -/
theorem twist_eq (X : Official β) : (Canon.PointedBraided.twist β ((comparison β).obj X)).hom =
    (comparison β).map ((pointedTwist (abelianCocycle β)).hom.app X) := by
  refine Eq.trans ?_ (VecG.map_mono (X := X) (Y := X) (Equiv.refl X.ι) (fun _ => rfl)
    fun i => (β (X.deg i) (X.deg i) : k)).symm
  exact Canon.VecG.monomial_congr (fun _ => rfl) _ (fun _ => rfl) fun _ => rfl

end Published3.Links.PointedBraided
