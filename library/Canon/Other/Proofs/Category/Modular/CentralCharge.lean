import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.SphericalDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The central charge of a pre-modular category

The multiplicative central charge is the Gauss sum normalised by the positive square root of the
dimension, and the additive one is a rational number, determined modulo `8`, of which it is the
exponential.
-/

open CategoryTheory MonoidalCategory
open scoped Real

namespace Canon

universe v u

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]

/-- The multiplicative central charge `ξ`: the Gauss sum `τ⁺` divided by the positive square root
of the dimension, the sum of the squares of the dimensions of the simple objects.


-/
noncomputable def multiplicativeCentralCharge : ℂ :=
  haveI : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  gaussSum ℂ C / (Real.sqrt (sphericalDim ℂ C).re : ℂ)

/-- The rational number `c` is an additive central charge: the multiplicative central charge is
`exp (2 π i c / 8)`. Such a `c` is determined modulo `8`, so it stands for a class in `ℚ / 8ℤ`.


-/
def IsAdditiveCentralCharge (c : ℚ) : Prop :=
  multiplicativeCentralCharge C = Complex.exp (2 * π * Complex.I * (c : ℂ) / 8)

end Canon
