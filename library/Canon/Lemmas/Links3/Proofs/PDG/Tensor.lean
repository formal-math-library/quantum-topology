/-
The tensor product of the proofs on p-DG modules as the official one.
-/
import Canon.Lemmas.PDG.Morita.TensorFunctor
import Canon.Published3.PDG.TensorFunctor

/-!
# The tensor product of a p-DG module and a p-complex

The proofs on p-DG modules tensor a module with the p-complex of another module.  The module that
they get, and the functor, are the official ones.

## Main results

* `Published3.Links.PDG.Tensor.tensorMod_eq`, `tensorFunctor_eq`
-/

namespace Published3.Links.PDG.Tensor

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : _root_.PDG.Alg k p δ} [Fact p.Prime]
  [CharP k p] (M : _root_.PDG.Mod A)

/-- The tensor product of the proofs is the official one. -/
theorem tensorMod_eq (V : _root_.PDG.Mod B) :
    _root_.PDG.Mod.tensorMod M V = Published3.PDG.tensor M V := rfl

/-- The functor of the proofs is the official one. -/
theorem tensorFunctor_eq :
    (_root_.PDG.Mod.tensorFunctor M : _root_.PDG.Mod B ⥤ _root_.PDG.Mod A) =
      Published3.PDG.tensorFunctor.obj M := rfl

end Published3.Links.PDG.Tensor
