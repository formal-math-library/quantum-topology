/-
Cusp forms of real weight with a multiplier system.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.Index

/-!
# Cusp forms of real weight

Theta series of half-integral weight are cusp forms in a sense that Mathlib's `CuspForm`, whose
weight is an integer, does not cover: the factor `(cτ + d) ^ w` is a branch and a multiplier of
absolute value one enters the transformation law.

## Main definitions

* `ModularForm.IsCuspFormOfRealWeight`: the cusp forms of real weight `w` on a subgroup of finite
  index of `SL(2, ℤ)` with a given multiplier.
-/

open Complex Filter Topology UpperHalfPlane
open scoped MatrixGroups Manifold

namespace ModularForm

/-- A cusp form of real weight `w` on the subgroup `Γ` of `SL(2, ℤ)` with the multiplier `v`: a
holomorphic function on the upper half-plane with `f (γτ) = v(γ) (cτ + d) ^ w f(τ)` on `Γ` that
tends to `0` at every cusp.

See more: standard notion (cusp form of real weight with a multiplier system)
Convention: the power is principal; `Γ` has finite index; the multiplier has absolute value one, and its consistency law is not asked apart, as the transformation law forces it unless `f = 0`; the cusps are all translates of `i∞` under `SL(2, ℤ)`. -/
structure IsCuspFormOfRealWeight (w : ℝ) (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle)
    (f : ℍ → ℂ) : Prop where
  /-- The group has finite index. -/
  finiteIndex : Γ.FiniteIndex
  /-- The function is holomorphic. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  /-- The function transforms under `Γ` with weight `w` and multiplier `v`. -/
  transform : ∀ (γ : Γ) (τ : ℍ),
    f ((γ : SL(2, ℤ)) • τ) = v γ * denom (γ : SL(2, ℤ)) τ ^ (w : ℂ) * f τ
  /-- The function vanishes at every cusp. -/
  zero_at_cusps : ∀ γ : SL(2, ℤ),
    Tendsto (fun τ : ℍ => denom γ τ ^ (-(w : ℂ)) * f (γ • τ)) atImInfty (𝓝 0)

end ModularForm
