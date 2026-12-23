import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.SlashActions

open UpperHalfPlane Asymptotics
open scoped MatrixGroups ModularForm Manifold

namespace ModularForm

/-- A function `f : ℍ → ℂ` is *modular for a congruence subgroup* in weight `k` when some
congruence subgroup `Γ' ≤ SL(2, ℤ)` (one containing `Γ(N)` for some `N ≠ 0`) makes `f` a modular
form of weight `k` in CDT's regime. That means `f ∣[k] γ = f` for every `γ ∈ Γ'`, `f` is
holomorphic on `ℍ`, and `f` is meromorphic at every cusp. Since the cusps are `SL(2, ℤ) · ∞`,
the last condition says that for every `γ ∈ SL(2, ℤ)`, `f ∣[k] γ` grows at most like
`e^{a · Im τ}` as `Im τ → ∞`, for some real `a`. A pole at a cusp is allowed, so this is wider
than Mathlib's `ModularForm Γ' k` (bounded at the cusps). Nothing is said about the
`q`-expansion or its coefficients. This notion of meromorphy at the cusps is absent from Mathlib
and is spelled out here, not declared separately.
See more: Calegari–Dimitrov–Tang, *The unbounded denominators conjecture*, J. Amer. Math.
Catalogue: nt-def-modular-for-a-congruence-subgroup. -/
def IsModularForCongruenceSubgroup (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∃ Γ' : Subgroup SL(2, ℤ), CongruenceSubgroup.IsCongruenceSubgroup Γ' ∧
    (∀ γ ∈ Γ', f ∣[k] γ = f) ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
    ∀ γ : SL(2, ℤ), ∃ a : ℝ, (f ∣[k] γ) =O[atImInfty] fun τ => Real.exp (a * τ.im)

end ModularForm
