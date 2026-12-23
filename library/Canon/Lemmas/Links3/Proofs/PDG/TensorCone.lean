import Canon.Lemmas.PDG.Morita.TensorCone
import Canon.Lemmas.PDG.Morita.TwistedRestriction
import Canon.Published3.PDG.TensorCone

/-!
# Tensor products of shifts and cones

The isomorphisms by which the proofs on p-DG modules move a cone or a shift of the first factor out
of a tensor product are the official ones.

## Main results

* `Published3.Links.PDG.TensorCone.tensorConeIso_eq`, `shiftTensorIso_eq`
-/

namespace Published3.Links.PDG.TensorCone

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : _root_.PDG.Alg k p δ} [Fact p.Prime]
  [CharP k p] (M : _root_.PDG.Mod A)

/-- The isomorphism of the proofs between `M ⊗ cone f` and `cone (id ⊗ f)` is the official one. -/
theorem tensorConeIso_eq {V W : _root_.PDG.Mod B} (f : V ⟶ W) :
    _root_.PDG.Mod.tensorConeIso M f = Published3.PDG.tensorConeIso M f :=
  Iso.ext <| _root_.PDG.Mod.Hom.ext <| TensorProduct.AlgebraTensorModule.ext (R := k)
    (A := A.carrier) (M := M.carrier) (N := (_root_.PDG.Mod.cone f).carrier) fun _ _ => rfl

/-- The isomorphism of the proofs between `M{t} ⊗ V` and `(M ⊗ V){t}` is the official one. -/
theorem shiftTensorIso_eq (V : _root_.PDG.Mod B) (t : ℤ) :
    _root_.PDG.Mod.shiftTensorIso M V t = Published3.PDG.shiftTensorIso M V t := rfl

end Published3.Links.PDG.TensorCone
