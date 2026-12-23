/-
The braided tensor categories of representations of a monoid, with the flip, and of the
Klein four-group, with its twisted braiding.
-/
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.Cells

/-!
# Braided tensor categories of representations

* `PrTensorLemmas.repBrTensCat k G`: the braided tensor category of all representations of a
  monoid `G` on vector spaces over `k`, with the symmetry of the underlying vector spaces.
* `PrTensorLemmas.kleinBrTensCat k`: the representations of the Klein four-group `ℤˣ × ℤˣ`
  with the twisted braiding, which is not symmetric; the same tensor category as
  `repBrTensCat k (ℤˣ × ℤˣ)`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

variable (k : Type u) [Field k]

/-- The braided tensor category of all representations of a monoid `G` on vector spaces
over `k`, with the tensor product of representations and the symmetry `v ⊗ w ↦ w ⊗ v`. -/
def repBrTensCat (G : Type) [Monoid G] : BrTensCat k where
  carrier := Action (ModuleCat.{u} k) G
  isPrTensor := isPrTensor_action k G

/-- The braided tensor category of all representations of the Klein four-group `ℤˣ × ℤˣ`
over `k`, with the twisted braiding `kleinBraiding k`, which is not symmetric. -/
noncomputable def kleinBrTensCat [NeZero (2 : k)] : BrTensCat k where
  carrier := Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)
  braided := kleinBraiding k
  isPrTensor := isPrTensor_action k (ℤˣ × ℤˣ)

end PrTensorLemmas
