import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Faithful comodules and the nilpotent cone

A finite-dimensional comodule whose coefficients generate the functions on `G = Spec H` separates
the Lie algebra.  In characteristic zero an element of the Lie algebra acts nilpotently in all
comodules as soon as it does so in one such comodule, and the differentials of the weights of a
torus in such a comodule span the dual of the Lie algebra of the torus.
-/

noncomputable section

open Coalgebra WithConv TensorProduct

universe u v w

namespace SatakeTheory.RankOne.HopfAlgebra

open _root_.HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k]

section Torus

variable {X : Type w} [AddCommGroup X]

/-- The differential of a character of a diagonalisable group, a linear form on its Lie
algebra. -/
def characterDifferential (χ : X) : Module.Dual k (PointDerivation k (AddMonoidAlgebra k X)) :=
  (LinearMap.applyₗ (AddMonoidAlgebra.single χ (1 : k))) ∘ₗ
    PointDerivation.toForm k (AddMonoidAlgebra k X)

/-- The value of the differential of a character. -/
theorem characterDifferential_apply (χ : X) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    characterDifferential χ x =
      PointDerivation.toForm k (AddMonoidAlgebra k X) x (AddMonoidAlgebra.single χ 1) :=
  rfl

end Torus

end SatakeTheory.RankOne.HopfAlgebra
