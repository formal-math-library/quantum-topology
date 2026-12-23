/-
The zero central algebra between two braided tensor categories.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.ZeroTensor
import Canon.PrTensor.Central

/-!
# The zero central algebra

Between any two braided tensor categories there is a central algebra: the zero tensor
category, the modules over the zero ring, with the constant central functor at its unit
object.

* `PrTensor.CentralAlg.zero A₁ A₃`: the zero central algebra.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

namespace CentralAlg

/-- The zero central algebra between two braided tensor categories: the zero tensor
category, the modules over the zero ring, with the constant central functor. -/
noncomputable def zero (A₁ A₃ : BrTensCat k) : CentralAlg A₁ A₃ where
  toTensCat := PrTensorLemmas.zeroTensCat k
  functor := (Functor.const (A₁.carrier × A₃.bop.carrier)).obj
    (𝟙_ (Center (PrTensorLemmas.zeroTensCat k).carrier))
  monoidal := PrTensorLemmas.constUnitMonoidalB _ _
  isProdBraided := PrTensorLemmas.isProdBraided_const_unit _ _ _
  isCocontinuousBilinear := PrTensorLemmas.isCocontinuousBilinear_of_subsingleton_hom
    PrTensor.subsingleton_hom_moduleCat_punit _

end CentralAlg

end PrTensor
