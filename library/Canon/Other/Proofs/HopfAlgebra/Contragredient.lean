import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Contragredient modules

The linear dual of a module over a Hopf algebra is again a module, through the antipode.
-/

namespace Canon

variable (k : Type*) (H : Type*) [CommRing k] [Ring H] [HopfAlgebra k H]

/-- `Q` is the contragredient of `W`: it is isomorphic to the linear dual of `W`, with `h` acting
on a functional by precomposition with the antipode of `h`.


-/
def IsContragredientOf (Q W : Type*) [AddCommGroup Q] [Module k Q] [Module H Q]
    [IsScalarTower k H Q] [AddCommGroup W] [Module k W] [Module H W] [IsScalarTower k H W] : Prop :=
  ∃ e : Q ≃ₗ[k] Module.Dual k W,
    ∀ (h : H) (x : Q) (w : W), e (h • x) w = e x (HopfAlgebra.antipode k h • w)

end Canon
