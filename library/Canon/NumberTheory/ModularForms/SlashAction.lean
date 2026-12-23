import Canon.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.LaurentSeries

open Matrix Filter
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section

namespace ModularForm

/-- A weakly modular function of weight `k` for a subgroup `Γ` of `SL(2, ℤ)` (in the source a
congruence subgroup): a meromorphic function `f` on `ℍ` with `f ∣[k] γ = f` for all `γ ∈ Γ`, that
is `f(γz) = (cz + d)^k f(z)`. The identity is asked at every point, poles included.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 1.11.
Catalogue: nt-def-weakly-modular-function. -/
structure IsWeaklyModular (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- `f` is meromorphic on the upper half-plane. -/
  meromorphicOn : MeromorphicOn (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  /-- `f` is invariant under the weight-`k` slash action of `Γ`. -/
  slash_eq : ∀ γ ∈ Γ, f ∣[k] γ = f

/-- A weakly modular function of weight `k` (of level one): a meromorphic function `f` on `ℍ` such
that `f(z) = (cz + d)^{-k} f(γz)` for all `γ = (a b; c d) ∈ SL(2, ℤ)` and all `z ∈ ℍ`.
See more: Stein, *Modular Forms: A Computational Approach*, Definition 1.4.
Catalogue: nt-def-weakly-modular-function-2. -/
structure IsLevelOneWeaklyModular (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- `f` is meromorphic on the upper half-plane. -/
  meromorphicOn : MeromorphicOn (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  /-- The weight-`k` transformation law under `SL(2, ℤ)`. -/
  eq_zpow_mul : ∀ (γ : SL(2, ℤ)) (z : ℍ),
    f z = ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-k) * f (γ • z)

end ModularForm

namespace UpperHalfPlane

/-- A Fourier expansion of period `h` of a function `f` on `ℍ`: a Laurent series
`Σ_{n ≥ m} aₙ Xⁿ` (its support is bounded below) such that `f(z) = Σ_{n ≥ m} aₙ e^{2πinz/h}` for
every `z ∈ ℍ`. The source's notion is the case `h = 1`.
See more: Stein, *Modular Forms: A Computational Approach*, §1.2, p. 3, unnumbered, following
(1.2.2).
Catalogue: nt-def-fourier-expansion. -/
def HasFourierExpansion (h : ℝ) (f : ℍ → ℂ) (a : LaurentSeries ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℤ => a.coeff n * Function.Periodic.qParam h z ^ n) (f z)

/-- A function `f` on `ℍ` is meromorphic at `∞` for the period `h > 0` if `f(z + h) = f(z)` and the
function `F` on the punctured disc with `F(e^{2πiz/h}) = f(z)` (Mathlib's `cuspFunction h f`) is
meromorphic at `q = 0`, i.e. `F(q) = Σ_{n ≥ m} aₙ qⁿ` near `0`. The source's case is `h = 1`; no
`h ≤ 0` is a period in this sense.
See more: Stein, *Modular Forms: A Computational Approach*, §1.2, p. 3–4, unnumbered, following
(1.2.3).
Catalogue: nt-def-meromorphic-at-infinity. -/
structure IsMeromorphicAtImInfty (h : ℝ) (f : ℍ → ℂ) : Prop where
  /-- The period is positive. -/
  pos : 0 < h
  /-- `f(z + h) = f(z)`. -/
  periodic : Function.Periodic (f ∘ ofComplex) h
  /-- `F` is meromorphic at `q = 0`. -/
  meromorphicAt : MeromorphicAt (cuspFunction h f) 0

/-- A function `f` on `ℍ` is holomorphic at `∞` for the period `h > 0` if it is meromorphic at `∞`
and its expansion `F(q) = Σ_{n ≥ m} aₙ qⁿ` has `m ≥ 0`: the order of `F` at `0` is non-negative
(`⊤` for `F = 0` near `0`).
See more: Stein, *Modular Forms: A Computational Approach*, §1.2, p. 4, unnumbered.
Catalogue: nt-def-holomorphic-at-infinity. -/
structure IsHolomorphicAtImInfty (h : ℝ) (f : ℍ → ℂ) : Prop extends IsMeromorphicAtImInfty h f where
  /-- The `q`-expansion has no negative powers of `q`. -/
  order_nonneg : 0 ≤ meromorphicOrderAt (cuspFunction h f) 0

/-- The `q`-expansion about `∞` of a function `f` on `ℍ` which is meromorphic at `∞` for the period
`h`: the Laurent series `Σ_{n ≥ m} aₙ Xⁿ` with `f(z) = Σ aₙ e^{2πinz/h}` for `Im z` large. With
`m` the order at `0` of `F = cuspFunction h f`, it is `X^m` times the Taylor series at `0` of
`q^{-m} F(q)` (Mathlib's `qExpansion`). For `h = 1` this is the `q`-expansion; for `h = H` the
expansion in powers of `q^{1/H}`. If `f` is not meromorphic at `∞` the value is junk.
See more: Stein, *Modular Forms: A Computational Approach*, §1.2, p. 4, unnumbered, naming (1.2.3).
See more: Stein, *Modular Forms: A Computational Approach*, p. 6, (1.3.2).
Catalogue: nt-def-q-expansion,
nt-def-fourier-expansion-of-a-weakly-modular-function-with-period-h. -/
def laurentQExpansion (h : ℝ) (f : ℍ → ℂ) : LaurentSeries ℂ :=
  HahnSeries.single (meromorphicOrderAt (cuspFunction h f) 0).untop₀ (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ (qExpansion h fun z =>
      Function.Periodic.qParam h z ^ (-(meromorphicOrderAt (cuspFunction h f) 0).untop₀) * f z)

end UpperHalfPlane

namespace ModularForm

/-- A modular function of weight `k` (of level one): a weakly modular function of weight `k` for
`SL(2, ℤ)` which is meromorphic at `∞` (for the period `1`).
See more: Stein, *Modular Forms: A Computational Approach*, Definition 1.5.
Catalogue: nt-def-modular-function-4. -/
structure IsLevelOneModularFunction (k : ℤ) (f : ℍ → ℂ) : Prop where
  /-- `f` is weakly modular of weight `k`. -/
  isLevelOneWeaklyModular : IsLevelOneWeaklyModular k f
  /-- `f` is meromorphic at `∞`. -/
  isMeromorphicAtImInfty : UpperHalfPlane.IsMeromorphicAtImInfty 1 f

/-- A function `f` on `ℍ` is holomorphic at the cusp `α ∈ ℙ¹(ℚ)` for `Γ ≤ SL(2, ℤ)` and weight `k`
if, for `γ = cuspMatrix α` (so `γ(∞) = α`), `f ∣[k] γ` is holomorphic at `∞` for the period
`H = cuspWidth Γ α`, the width of `∞` for `γ⁻¹ Γ γ`. If `Γ` has no such width (`H = 0`, as for
groups of infinite index) no function is holomorphic at `α`.
See more: Stein, *Modular Forms: A Computational Approach*, p. 7, unnumbered, completing the
discussion begun with (1.3.2) on p. 6.
Catalogue: nt-def-holomorphic-at-a-cusp. -/
def IsHolomorphicAtCusp (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) (α : OnePoint ℚ) : Prop :=
  UpperHalfPlane.IsHolomorphicAtImInfty (ModularGroup.cuspWidth Γ α)
    (f ∣[k] ModularGroup.cuspMatrix α)

end ModularForm
