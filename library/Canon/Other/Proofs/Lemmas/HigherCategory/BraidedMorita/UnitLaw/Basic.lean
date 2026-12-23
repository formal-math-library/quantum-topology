import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity
import Canon.Other.Proofs.Lemmas.Category.Center.TensorObject

/-!
# The functors underlying an identity

The structure morphisms of the two functors from a braided category to the tensor category
underlying its identity algebra are trivial.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] (A : BraidedTensorCat.{w, v, u} k)

namespace CentralAlgebra

/-- The functor on the left factor of an identity has trivial unit comparison. -/
theorem id_leftFunctor_ε : ε (CentralAlgebra.id A).leftFunctor = 𝟙 (𝟙_ A.carrier) :=
  Category.id_comp _

/-- The functor on the left factor of an identity has trivial tensor comparisons. -/
theorem id_leftFunctor_μ (x y : A.carrier) :
    μ (CentralAlgebra.id A).leftFunctor x y = 𝟙 (x ⊗ y) :=
  Category.id_comp _

/-- The functor on the right factor of an identity has trivial unit comparison. -/
theorem id_rightFunctor_ε : ε (CentralAlgebra.id A).rightFunctor = 𝟙 (𝟙_ A.carrier) :=
  Category.id_comp _

/-- The functor on the right factor of an identity has trivial tensor comparisons. -/
theorem id_rightFunctor_μ (x y : A.carrier) :
    μ (CentralAlgebra.id A).rightFunctor x y = 𝟙 (x ⊗ y) :=
  Category.id_comp _

end CentralAlgebra

end Canon
