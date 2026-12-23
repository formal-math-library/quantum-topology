import Canon.Other.Proofs.Category.Fusion.FPDim
import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pseudo-unitary fusion categories

A fusion category over the complex numbers is pseudo-unitary when its global dimension is its
Frobenius–Perron dimension.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

/-- A fusion category over `ℂ` is pseudo-unitary if its global dimension, formed with squared
norms and so without a pivotal structure, equals its Frobenius–Perron dimension.

-/
def IsPseudoUnitary (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C] : Prop :=
  globalDim ℂ C = (fpDimCategory ℂ C : ℂ)

end Canon
