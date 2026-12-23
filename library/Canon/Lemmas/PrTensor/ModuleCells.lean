/-
The braided tensor category of modules over a commutative algebra, a source of cells of the
Morita theory of braided tensor categories.
-/
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Centered

/-!
# Cells from modules over a commutative algebra

* `PrTensorLemmas.moduleBrTensCat k R`: the braided tensor category, in the presentable
  setting over `k`, of all modules over a commutative `k`-algebra `R`.

With `PrTensorLemmas.regularCentralAlg` and `PrTensor.CenteredBimod.regular` it gives, for
every commutative algebra, an object, a 1-morphism and a 2-morphism of the Morita theory of
braided tensor categories whose properties are those of the algebra.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- The braided tensor category, in the presentable setting over `k`, of all modules over a
commutative `k`-algebra `R`, with the tensor product over `R` and the symmetry
`m ⊗ n ↦ n ⊗ m`. -/
def moduleBrTensCat : BrTensCat k where
  carrier := ModuleCat.{u} R
  isPrTensor := isPrTensor_moduleCat_algebra k R

end PrTensorLemmas
