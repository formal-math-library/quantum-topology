import Canon.NumberTheory.ModularForms.ModularGroup
import Canon.NumberTheory.ModularForms.Cusps
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Order.Filter.Germ.Basic

open Matrix Filter
open scoped MatrixGroups UpperHalfPlane Manifold OnePoint

noncomputable section

namespace CongruenceSubgroup

/-- The level of a congruence subgroup `Γ ≤ SL(2, ℤ)`: the least positive integer `N` with
`Γ(N) ≤ Γ`. A subgroup which is not a congruence subgroup gets the value `0`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 22, prose.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 1.9.
Original citation: Milne, Modular Functions and Modular Forms, p. 28.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, Definition 6.2(2); Darmon,
Diamond, Taylor, Fermat's Last Theorem; Sutherland, 18.783 Elliptic Curves (Spring 2021), Lecture
18, Definition 18.11.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 1.9, final sentence.
Catalogue: nt-def-level-of-a-congruence-subgroup. -/
def level (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ Gamma N ≤ Γ}

end CongruenceSubgroup

namespace ModularCurve

/-- The open modular curve `Y_Γ = Γ\ℍ` of a subgroup `Γ ≤ SL(2, ℤ)` (in the sources a congruence
subgroup): the set of `Γ`-orbits in the upper half-plane with the quotient topology; its analytic
structure is `OpenCurve.IsHolomorphicOn`. For `Γ = Γ₀(N), Γ₁(N), Γ(N)` it is `Y₀(N), Y₁(N), Y(N)`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-con-modular-curve-open-affine. -/
abbrev OpenCurve (Γ : Subgroup SL(2, ℤ)) : Type := MulAction.orbitRel.Quotient Γ ℍ

/-- The projection `π : ℍ → Y_Γ` sending `τ` to its `Γ`-orbit.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-con-modular-curve-open-affine. -/
abbrev OpenCurve.mk (Γ : Subgroup SL(2, ℤ)) : ℍ → OpenCurve Γ := Quotient.mk _

/-- The analytic structure of `Y_Γ`: `f : Y_Γ → ℂ` is holomorphic on `U` when `U` is open and
`f ∘ π` is holomorphic on `π⁻¹(U)`. So the local ring at `π(τ)` is that of germs at `τ` of
holomorphic functions invariant under the stabiliser `G_τ ⊆ Γ`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-con-modular-curve-open-affine. -/
def OpenCurve.IsHolomorphicOn {Γ : Subgroup SL(2, ℤ)} (U : Set (OpenCurve Γ))
    (f : OpenCurve Γ → ℂ) : Prop :=
  IsOpen U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ OpenCurve.mk Γ) (OpenCurve.mk Γ ⁻¹' U)

open ExtendedUpperHalfPlane

/-- The compactified modular curve `X_Γ = Γ\(ℍ ∪ ℙ¹(ℚ))`: `Y_Γ` with the finitely many cusps
`Γ\ℙ¹(ℚ) = ModularGroup.Cusps Γ` adjoined, with the quotient of the Satake topology on
`ExtendedUpperHalfPlane`; its analytic structure is `CompactCurve.IsHolomorphicOn`. For
`Γ = Γ₀(N), Γ₁(N), Γ(N)` it is `X₀(N), X₁(N), X(N)`. Milne's Remark 2.26 names these curves in
passing, as quotients of `ℍ* = ℍ ∪ ℙ¹(ℚ)`.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Original citation: Milne, Modular Functions and Modular Forms, Remark 2.26.
See more: Sutherland, 18.786 Number Theory II, Lecture 4 (2024), §4.2.
Catalogue: nt-con-modular-curve-compactified. -/
abbrev CompactCurve (Γ : Subgroup SL(2, ℤ)) : Type :=
  MulAction.orbitRel.Quotient Γ ExtendedUpperHalfPlane

/-- The projection `ℍ ∪ ℙ¹(ℚ) → X_Γ` sending a point to its `Γ`-orbit.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-con-modular-curve-compactified. -/
abbrev CompactCurve.mk (Γ : Subgroup SL(2, ℤ)) : ExtendedUpperHalfPlane → CompactCurve Γ :=
  Quotient.mk _

/-- The analytic structure of `X_Γ`: `f : X_Γ → ℂ` is holomorphic on `U` when `U` is open, `f` is
continuous on `U`, and `f ∘ π` is holomorphic on `π⁻¹(U) ∩ ℍ`; at a cusp of width `h` this says
`f` is a holomorphic function of `q^{1/h}` (removable singularity theorem).

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-con-modular-curve-compactified. -/
def CompactCurve.IsHolomorphicOn {Γ : Subgroup SL(2, ℤ)} (U : Set (CompactCurve Γ))
    (f : CompactCurve Γ → ℂ) : Prop :=
  IsOpen U ∧ ContinuousOn f U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
    (f ∘ CompactCurve.mk Γ ∘ ofUpperHalfPlane) ((CompactCurve.mk Γ ∘ ofUpperHalfPlane) ⁻¹' U)

/-- A function `f : X_Γ → ℂ` is meromorphic when near every point `x` it is a quotient `g / h` of
holomorphic functions, `h` vanishing nowhere except possibly at `x`; the value `f x` is free.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-def-field-of-modular-functions-for. -/
def CompactCurve.IsMeromorphic {Γ : Subgroup SL(2, ℤ)} (f : CompactCurve Γ → ℂ) : Prop :=
  ∀ x, ∃ U, x ∈ U ∧ ∃ g h : CompactCurve Γ → ℂ, IsHolomorphicOn U g ∧ IsHolomorphicOn U h ∧
    ∀ y ∈ U, y ≠ x → h y ≠ 0 ∧ f y = g y / h y

/-- The field `K_Γ` of meromorphic functions on `X_Γ`: the ring generated by the meromorphic
functions, as functions modulo equality off a finite set (the poles carry no value).

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 23, prose.
Catalogue: nt-def-field-of-modular-functions-for. -/
def modularFunctionField (Γ : Subgroup SL(2, ℤ)) :
    Subring (Germ (cofinite : Filter (CompactCurve Γ)) ℂ) :=
  Subring.closure {φ | ∃ f, CompactCurve.IsMeromorphic f ∧ Germ.ofFun f = φ}

/-- The ramification index `e_τ = #(G_τ / (G_τ ∩ Γ))` at `τ ∈ ℍ ∪ ℙ¹(ℚ)`, `G_τ` the stabiliser of
`τ` in `PSL(2, ℤ)`, computed in `SL(2, ℤ)` as `[G̃_τ : G̃_τ ∩ ±Γ]` (`-1` fixes every point). At a
cusp it is the width.

See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 24, Examples and exercises, item 2.
Catalogue: nt-def-ramification-index. -/
def ramificationIndex (Γ : Subgroup SL(2, ℤ)) (τ : ExtendedUpperHalfPlane) : ℕ :=
  (Γ ⊔ Subgroup.center SL(2, ℤ)).relIndex (MulAction.stabilizer SL(2, ℤ) τ)

end ModularCurve
