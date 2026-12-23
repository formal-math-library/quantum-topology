import Canon.Lemmas.TensorCat.GCrossed.OfBraidedTwist
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Grading

/-!
# Graded vector spaces as a crossed category with trivial action

* `TensorCat.VecG.crossedOfHom ζ φ`: `Vec_G^(ω,c)` graded along a homomorphism `φ` to an abelian
  group, with trivial action and its own braiding.
-/

universe w w' u

namespace TensorCat.VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] (ζ : mulAbelianCocycles₃ A kˣ)
  {Z : Type w'} [CommGroup Z] (φ : A →* Z)

/-- The braided crossed structure of `Vec_G^(ω,c)` graded along `φ`, with trivial action. -/
def crossedOfHom : BraidedGCrossed k Z (VecG k (toCocycle ζ)) :=
  BraidedGCrossed.ofBraided k (gradingOfHom φ) (fun g h X hX => by
    rwa [mul_comm g h, mul_inv_cancel_right])

end TensorCat.VecG
