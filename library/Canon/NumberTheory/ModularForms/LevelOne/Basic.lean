import Canon.NumberTheory.ModularForms.SlashAction
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule

open Filter Asymptotics
open scoped MatrixGroups UpperHalfPlane Manifold

noncomputable section

namespace EisensteinSeries

/-- The nonnormalised Eisenstein series `G_k(z) = Σ'_{(m, n) ∈ ℤ², (m, n) ≠ (0, 0)} (mz + n)^{-k}`
on the upper half-plane (`eisSummand k (m, n) z = (mz + n)^{-k}`). For `k ≥ 3` the sum converges
absolutely; it vanishes for odd `k` (the terms at `v` and `-v` cancel), so the usual case is
even `k ≥ 4`. For `k ≤ 2` the family is not summable and the value is `0` (junk). Only the values
on `ℍ` are defined; the value at the cusps is `UpperHalfPlane.valueAtInfty` of this function.
Zagier's `EisensteinSeries.G` and Mathlib's `PeriodPair.G` of `ℤz + ℤ` are `½ G_k`, resp. `G_k`.
See more: Stein, *Modular Forms: A Computational Approach*, p. 13, unnumbered, (2.1.1).
Original citation: Milne, Modular Functions and Modular Forms, §4.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §3.3, proof of Proposition 3.12.
Catalogue: nt-def-eisenstein-series-g-k-for-sl-2-z. -/
def nonnormalizedG (k : ℕ) (z : ℍ) : ℂ :=
  ∑' v : ({0}ᶜ : Set (Fin 2 → ℤ)), eisSummand k v z

end EisensteinSeries

namespace UpperHalfPlane

/-- The order of vanishing `ord_w(f)` at `w ∈ ℍ` of a function `f` on `ℍ`: the order at `w` of the
meromorphic function `f ∘ ofComplex` on `{Im > 0}`, i.e. the largest `n` with `f(z)/(z - w)^n`
holomorphic at `w`. It is `⊤` if `f` vanishes near `w` (the source excludes `f = 0`), and `0` if
`f` is not meromorphic at `w` (junk).
See more: Stein, *Modular Forms: A Computational Approach*, §2.2, p. 17, unnumbered.
Catalogue: nt-def-order-of-vanishing. -/
def orderAt (f : ℍ → ℂ) (w : ℍ) : WithTop ℤ :=
  meromorphicOrderAt (f ∘ ofComplex) w

/-- The order of vanishing `ord_∞(f)` at `∞` of a function `f` on `ℍ` of period `1`: the order at
`q = 0` of `F` with `f(z) = F(e^{2πiz})` (`cuspFunction 1 f`), i.e. the least `m` with `a_m ≠ 0`
in the `q`-expansion `f = Σ_{n ≥ m} aₙ qⁿ`. It is `⊤` if `F` vanishes near `0` (the source
excludes `f = 0`), and `0` if `f` is not meromorphic at `∞` (junk).
See more: Stein, *Modular Forms: A Computational Approach*, §2.2, p. 17, unnumbered.
Catalogue: nt-def-order-of-vanishing. -/
def orderAtImInfty (f : ℍ → ℂ) : WithTop ℤ :=
  meromorphicOrderAt (cuspFunction 1 f) 0

/-- A function `f` on `ℍ` has subexponential growth if for every `C > 0` (not merely for some
`C`), `f(x + iy) = O(e^{Cy})` as `y → ∞` and `f(x + iy) = O(e^{C/y})` as `y → 0`, uniformly in
`x`. This is the source's growth condition on a holomorphic modular form. The source's
`Γ ≤ SL(2, ℝ)` is discrete of finite covolume (`vol(Γ\ℍ) < ∞`, implicit in its §1.1). For such
`Γ` the carrier of `M_k(Γ)` is Mathlib's `ModularForm (Γ.map toGL) k`. Without finite covolume
the two differ: for `Γ = {1}`, `z ↦ e^{-iz}` lies in `ModularForm` but does not have
subexponential growth.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered.
Catalogue: nt-def-modular-form-7. -/
structure HasSubexponentialGrowth (f : ℍ → ℂ) : Prop where
  /-- `f(x + iy) = O(e^{Cy})` as `y → ∞`, for every `C > 0`. -/
  isBigO_atImInfty : ∀ C : ℝ, 0 < C → f =O[atImInfty] fun z => Real.exp (C * z.im)
  /-- `f(x + iy) = O(e^{C/y})` as `y → 0`, for every `C > 0`. -/
  isBigO_im_nhdsGT_zero : ∀ C : ℝ, 0 < C →
    f =O[comap UpperHalfPlane.im (nhdsWithin 0 (Set.Ioi 0))] fun z => Real.exp (C / z.im)

end UpperHalfPlane

namespace ModularForm

/-- The graded ring of modular forms `M_*(Γ) = ⊕_{k ∈ ℤ} M_k(Γ)` of a subgroup `Γ ≤ GL(2, ℝ)`,
with the multiplication `M_k(Γ) × M_l(Γ) → M_{k+l}(Γ)` of functions. It is a commutative ring
when `Γ` has determinant `±1` (`ModularForm.instGCommRing`), and a `ℂ`-algebra when `Γ` has
determinant one (`ModularForm.instGAlgebra`); both hold for `Γ = Γ'.map toGL`, `Γ' ≤ SL(2, ℝ)`
discrete. It is the source's `M_*(Γ')` when `Γ'` also has finite covolume (`vol(Γ'\ℍ) < ∞`,
implicit in the source). Otherwise its summands need not satisfy the source's growth condition.
The negative weights are kept; that they vanish is a theorem about `Γ`.
See more: Zagier, *Elliptic modular forms and their applications* (1-2-3 of Modular Forms), §1.1,
unnumbered.
Catalogue: nt-def-ring-of-modular-forms. -/
abbrev GradedRing (Γ : Subgroup (GL (Fin 2) ℝ)) : Type :=
  DirectSum ℤ (ModularForm Γ)

/-- A modular form of real weight `k` and multiplier `C ∈ ℂ` for Hecke's group `Γ₀(λ)`, generated
by `z ↦ z + λ` and `z ↦ -1/z` (`λ > 0`): a holomorphic `f` on `ℍ` with `f(z + λ) = f(z)`,
`f(-1/z) = C (z/i)^k f(z)` (principal branch: `Re(z/i) > 0`), and holomorphic at `i∞`, i.e.
`f = Σ_{n ≥ 0} aₙ e^{2πinz/λ}`. Periodicity and `λ > 0` are part of
`UpperHalfPlane.IsHolomorphicAtImInfty λ f`. For `λ = 1` and `k` even, the level-one modular
forms of weight `k` are those of multiplier `C = i^k`, not `C = 1`.
Original citation: Milne, Modular Functions and Modular Forms, Remark 9.4.
See more: Brent, Polynomial interpolation of modular forms for Hecke groups, arXiv:2007.13844,
Definition 3 (also §1.2).
Catalogue: nt-def-modular-form-with-multiplier-system. -/
structure IsModularFormWithMultiplier (lam k : ℝ) (C : ℂ) (f : ℍ → ℂ) : Prop where
  /-- `f` is holomorphic on `ℍ`. -/
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f
  /-- `f(-1/z) = C (z/i)^k f(z)`. -/
  apply_S_smul : ∀ z : ℍ,
    f (ModularGroup.S • z) = C * ((z : ℂ) / Complex.I) ^ (k : ℂ) * f z
  /-- `f` is `λ`-periodic and holomorphic at `i∞`. -/
  isHolomorphicAtImInfty : UpperHalfPlane.IsHolomorphicAtImInfty lam f

end ModularForm
