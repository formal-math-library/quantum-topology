import Canon.Lemmas.PDG.Morita.Derived
import Canon.Published3.PDG.TensorCone

/-!
# The shift of a tensor product in the proofs and officially

The isomorphism of `M ⊗ V{t}` with `(M ⊗ V){t}` of the proofs is the official one.
-/

namespace Published3.Links.PDG.TensorShift

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : _root_.PDG.Alg k p δ} [Fact p.Prime]
  [CharP k p]

/-- **A shift of the second factor of a tensor product.** -/
theorem tensorShiftIso_eq (M : _root_.PDG.Mod A) (V : _root_.PDG.Mod B) (t : ℤ) :
    Published3.PDG.tensorShiftIso M V t = M.tensorShiftIso V t :=
  rfl

end Published3.Links.PDG.TensorShift
