import Canon.NumberTheory.EllipticCurve.LFunction
import Canon.NumberTheory.ModularForms.DeligneSerre.Geometric
import Mathlib.RingTheory.Kaehler.Basic

open IsDedekindDomain NumberField Polynomial

namespace WeierstrassCurve

section Global

variable {K : Type*} [Field K] [NumberField K]

/-- A Weierstrass equation over a number field `K` is globally minimal if it is a minimal
Weierstrass equation (integral, with discriminant of least valuation) over the completion `K_v` at
every finite place `v`.
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-con-global-minimal-weierstrass-model. -/
def IsGlobalMinimal (W : WeierstrassCurve K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    (W.baseChange (v.adicCompletion K)).IsMinimal (v.adicCompletionIntegers K)

/-- A global minimal Weierstrass model `W^min` of `W`: a change of variables `C` over `K` such
that `C • W` is minimal over every `K_v`. Over `ℚ` (class number one) one exists for every `W`;
over a general number field the type may be empty.
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-con-global-minimal-weierstrass-model. -/
structure GlobalMinimalModel (W : WeierstrassCurve K) where
  /-- The change of variables taking `W` to the minimal equation. -/
  toVariableChange : VariableChange K
  /-- The transformed equation `C • W` is minimal at every finite place. -/
  isGlobalMinimal : (toVariableChange • W).IsGlobalMinimal

/-- The Weierstrass equation `W^min = C • W` of a global minimal model.
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-con-global-minimal-weierstrass-model. -/
abbrev GlobalMinimalModel.model {W : WeierstrassCurve K} (M : W.GlobalMinimalModel) :
    WeierstrassCurve K :=
  M.toVariableChange • W

/-- `W` is semistable if at every finite place `v` its minimal model over `K_v` has good or
multiplicative reduction (equivalently, no additive reduction).
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-def-semistable-elliptic-curve-2. -/
def IsSemistable (W : WeierstrassCurve K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    (W.minimalAt v).HasGoodReduction (v.adicCompletionIntegers K) ∨
      (W.minimalAt v).HasMultiplicativeReduction (v.adicCompletionIntegers K)

end Global

open scoped Classical in
/-- The minimal discriminant `Δ_E^min ∈ ℚ` of `W` over `ℚ`: the discriminant of a global
minimal model (independent of the choice, the changes between two being `u = ±1`). The value `0`
when `W` has no global minimal model never occurs (class number one).
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-def-minimal-discriminant-of-an-elliptic-curve. -/
noncomputable def minimalDiscriminant (W : WeierstrassCurve ℚ) : ℚ :=
  if h : Nonempty W.GlobalMinimalModel then h.some.model.Δ else 0

section Differential

variable {F : Type*} [Field F]

/-- The invariant differential `ω = dx / (2y + a₁x + a₃)` of `W`, in the Kähler
differentials of its function field `F(W)` over `F`; junk `0` when `2y + a₁x + a₃ = 0`
(characteristic `2`, `a₁ = a₃ = 0`).
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-con-n-ron-differential. -/
noncomputable def kaehlerInvariantDifferential (W : WeierstrassCurve F) :
    KaehlerDifferential F W.toAffine.FunctionField :=
  (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (Affine.CoordinateRing.mk W.toAffine W.toAffine.polynomialY))⁻¹ •
    KaehlerDifferential.D F W.toAffine.FunctionField
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (Affine.CoordinateRing.mk W.toAffine (C X)))

/-- The Néron differential `ω_E^Néron` of a global minimal model `M = (C, …)` of `W`,
transported to `W`'s own function field: the invariant differential of `C • W` pulled back
along `(x, y) = (u²x' + r, u³y' + u²sx' + t)`, which is `u • ω_W` (Silverman III.1.3(b)).
Two global minimal models over `ℚ` differ by `u = ±1`, so their Néron differentials agree up
to sign.
See more: darmon-diamond-taylor-flt, p. 21, prose.
Catalogue: nt-con-n-ron-differential. -/
noncomputable def GlobalMinimalModel.neronDifferential {K : Type*} [Field K] [NumberField K]
    {W : WeierstrassCurve K} (M : W.GlobalMinimalModel) :
    KaehlerDifferential K W.toAffine.FunctionField :=
  (M.toVariableChange.u : K) • W.kaehlerInvariantDifferential

end Differential

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A minimal Weierstrass equation has non-split multiplicative reduction if it has multiplicative
reduction (a node) whose tangent slopes are not defined over the residue field (only over its
quadratic extension), i.e. multiplicative but not split multiplicative reduction.
See more: darmon-diamond-taylor-flt, §1.1, unnumbered.
Catalogue: nt-def-split-non-split-multiplicative-reduction. -/
@[mk_iff]
class HasNonsplitMultiplicativeReduction (W : WeierstrassCurve K) : Prop
    extends W.HasMultiplicativeReduction R where
  /-- The tangent slopes at the node are not defined over the residue field. -/
  nonsplit : ¬ W.HasSplitMultiplicativeReduction R

/-- The local L-factor `L(E/K, s) = P(q^{-s})⁻¹ ∈ ℂ`, `q = #k_R`, `P = localPolynomial`
read off the minimal model: `(1 - q^{-s})⁻¹` split multiplicative, `(1 + q^{-s})⁻¹`
non-split, `1` additive, `(1 - a q^{-s} + q^{1-2s})⁻¹` good. Junk (`q = 0`) for an infinite
residue field.
See more: darmon-diamond-taylor-flt, equation (1.1.4).
See more: darmon-diamond-taylor-flt, equation (1.1.5).
Catalogue: nt-def-local-l-function-of-an-elliptic-curve-multiplicative-reducti,
nt-def-local-l-function-of-an-elliptic-curve-additive-reduction-cas. -/
noncomputable def localLFactor (W : WeierstrassCurve K) (s : ℂ) : ℂ :=
  (aeval ((Nat.card (IsLocalRing.ResidueField R) : ℂ) ^ (-s)) (W.localPolynomial R))⁻¹

end Local

/-- The conductor `N_E = ∏_p p^{m_p(E)} ∈ ℕ` of `W` over `ℚ`, for conductor exponents
`f = (m_p)`: the absolute norm of the conductor ideal `∏_p (p)^{m_p}` of `𝓞 ℚ`. It is a
function of the exponent data `f`, determined by `W` alone when `W` has no additive reduction
at `2`, `3`.
Junk `1` when `f` has infinite support, which happens exactly for singular equations (for the
cusp `y² = x³` every place is additive, so every `m_p ≥ 2` and `∏ᶠ` falls back to `1`).
See more: darmon-diamond-taylor-flt, §1.1, unnumbered.
Catalogue: nt-con-conductor-of-an-elliptic-curve-over-q. -/
noncomputable def ConductorExponent.natConductor {W : WeierstrassCurve ℚ}
    (f : W.ConductorExponent) : ℕ :=
  Ideal.absNorm f.conductor

section Tate

variable {p : ℕ} [Fact p.Prime]

/-- `q ∈ ℚ_p` is a Tate period of `E`: `0 < |q| < 1` and `j(E) = j(q) = c₄(q)³ / Δ(q)`, with
`c₄(q)`, `Δ(q)` the coefficients of the Tate curve `E_q` evaluated at `q` (Tate's series `q(1/j)`
of (1.1.3) inverts `j(q) = 1/q + 744 + ⋯` on the punctured unit disc).
See more: darmon-diamond-taylor-flt, §1.1, unnumbered.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
def IsTatePeriod (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] (q : ℚ_[p]) : Prop :=
  q ≠ 0 ∧ ‖q‖ < 1 ∧
    W.j = (∑' n, ((PowerSeries.coeff n tateCurve.c₄ : ℤ) : ℚ_[p]) * q ^ n) ^ 3 /
      ∑' n, ((PowerSeries.coeff n tateCurve.Δ : ℤ) : ℚ_[p]) * q ^ n

open scoped Classical in
/-- Tate's `p`-adic period `q ∈ pℤ_p` of `E/ℚ_p`: the Tate period of `E`, which exists when
`j` is non-integral (multiplicative or potentially multiplicative reduction); junk `0` when there is
none (potentially good reduction).
See more: darmon-diamond-taylor-flt, §1.1, unnumbered.
Catalogue: nt-con-tate-period-of-an-elliptic-curve-p-adic. -/
noncomputable def tatePeriod (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] : ℚ_[p] :=
  if h : ∃ q, W.IsTatePeriod q then h.choose else 0

end Tate

end WeierstrassCurve
