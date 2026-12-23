/-
The zero functor between two centered bimodule categories.
-/
import Canon.Lemmas.PrTensor.BimodZero
import Canon.PrTensor.Centered

/-!
# The zero centered bimodule functor

The zero functor between two centered bimodule categories commutes with every centered
structure, since its values are zero objects.

* `PrTensorLemmas.zeroCenteredHom M N`: the zero functor as a centered bimodule functor.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

variable {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The zero functor between two centered bimodule categories, a centered bimodule
functor. -/
noncomputable def zeroCenteredHom (M N : CenteredBimod C D) : M ⟶ N where
  toHom := zeroBimodHom M.toBimodCatB N.toBimodCatB
  centering_comm := fun _ _ => (isZero_bimodZeroObject N.toBimodCatB).eq_of_src _ _

/-- The zero centered bimodule functor sends every object to a zero object. -/
theorem isZero_zeroCenteredHom_obj (M N : CenteredBimod C D) (m : M.toBimodCatB.carrier) :
    IsZero ((zeroCenteredHom M N).toHom.toBimoduleFunctor.toFunctor.obj m) :=
  isZero_bimodZeroObject N.toBimodCatB

end PrTensorLemmas
