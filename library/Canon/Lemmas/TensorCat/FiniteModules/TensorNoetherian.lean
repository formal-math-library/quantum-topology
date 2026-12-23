/-
The tensor product of two finite-dimensional algebras is a Noetherian ring.
-/
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tensor product of finite-dimensional algebras is Noetherian

For algebras `A` and `B` that are finite-dimensional over a field `k`, the algebra `A ⊗[k] B`
is finite-dimensional, hence a Noetherian ring (`isNoetherianRing_tensorProduct`). So its
finitely generated modules form an abelian category, like those of `A` and of `B`.
-/

open TensorProduct

universe v w

namespace TensorCat.FiniteModules

/-- The tensor product over a field `k` of two finite-dimensional `k`-algebras is a
Noetherian ring. -/
theorem isNoetherianRing_tensorProduct (k : Type w) [Field k] (A B : Type v) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    IsNoetherianRing (A ⊗[k] B) :=
  IsNoetherianRing.of_finite k (A ⊗[k] B)

end TensorCat.FiniteModules
