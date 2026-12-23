import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

noncomputable section

namespace Real

/-- Tate's archimedean `L`-factor of a quasi-character of `ℝ^×`: for `ω(x) = |x|^r (sgn x)^m`
(`m ∈ {0, 1}`), `L(s, ω) = π^{-(s+r+m)/2} Γ((s+r+m)/2) = Γ_ℝ(s + r + m)`.
See more: jacquet-langlands-gl2, §5, p.96, prose.
Catalogue: nt-def-local-l-function-gl-1-archimedean-tate-gamma-factor. -/
def tateLFactor (ω : ℝˣ →* ℂˣ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s + (GLTwo.parameters ω).1 + (GLTwo.parameters ω).2.val)

/-- Tate's archimedean root number of a quasi-character of `ℝ^×`: for `ω(x) = |x|^r (sgn x)^m`
and `ψ_u(x) = e^{2πiux}` (`u ≠ 0`), `ε(s, ω, ψ_u) = (i sgn u)^m |u|^{s+r-1/2}`.
See more: jacquet-langlands-gl2, §5, p.96, prose.
Catalogue: nt-def-local-epsilon-factor-root-number-archimedean. -/
def tateEpsilonFactor (ω : ℝˣ →* ℂˣ) (u : ℝˣ) (s : ℂ) : ℂ :=
  ((|(u : ℝ)| : ℝ) : ℂ) ^ (s + (GLTwo.parameters ω).1 - 1 / 2) *
    (Complex.I * (((u : ℝ) / |(u : ℝ)| : ℝ) : ℂ)) ^ (GLTwo.parameters ω).2.val

end Real

namespace Complex

/-- Tate's archimedean `L`-factor of a quasi-character of `ℂ^×`: for `ω(z) = |z|_ℂ^r z^m z̄^n`
(`min(m, n) = 0`, `|z|_ℂ = z z̄`), `L(s, ω) = 2 (2π)^{-(s+r+m+n)} Γ(s+r+m+n) = Γ_ℂ(s + r + m + n)`;
`2r + m + n` is the derivative at `0` of `t ↦ ω(eᵗ)`, `m + n` the norm of that of `θ ↦ ω(e^{iθ})`.
See more: jacquet-langlands-gl2, §5, p.96, prose.
Catalogue: nt-def-local-l-function-gl-1-archimedean-tate-gamma-factor. -/
def tateLFactor (ω : ℂˣ →* ℂˣ) (s : ℂ) : ℂ :=
  Complex.Gammaℂ (s + (deriv (fun t : ℝ => (ω (Units.mk0 (exp t) (exp_ne_zero _)) : ℂ)) 0 +
    ((‖deriv (fun t : ℝ => (ω (Units.mk0 (exp (I * t)) (exp_ne_zero _)) : ℂ)) 0‖ : ℝ) : ℂ)) / 2)

/-- Tate's archimedean root number of a quasi-character of `ℂ^×`: for `ω(z) = |z|_ℂ^r z^m z̄^n`
and `ψ_w(z) = e^{4πi Re(wz)}` (`w ≠ 0`), `ε(s, ω, ψ_w) = i^{m+n} ω(w) |w|_ℂ^{s-1/2}`, `|w|_ℂ = w w̄`;
`m + n` is the norm of the derivative at `0` of `θ ↦ ω(e^{iθ})`.
See more: jacquet-langlands-gl2, §5, p.96, prose.
Catalogue: nt-def-local-epsilon-factor-root-number-archimedean. -/
def tateEpsilonFactor (ω : ℂˣ →* ℂˣ) (w : ℂˣ) (s : ℂ) : ℂ :=
  (ω w : ℂ) *
    I ^ ((‖deriv (fun t : ℝ => (ω (Units.mk0 (exp (I * t)) (exp_ne_zero _)) : ℂ)) 0‖ : ℝ) : ℂ) *
    ((normSq (w : ℂ) : ℝ) : ℂ) ^ (s - 1 / 2)

end Complex

namespace Real.GLTwo

/-- The `L`-factor of `π(μ₁, μ₂)` of `GL(2, ℝ)`: `L(s, π) = L(s, μ₁) L(s, μ₂)`. (For `π(ω)`,
`L(s, π) = L(s, ω)` is `Complex.tateLFactor ω`.)
See more: jacquet-langlands-gl2, §5, p.96-97, prose.
Catalogue: nt-def-local-l-function-and-epsilon-factor-of-a-representation-of-g-2. -/
def principalLFactor (μ₁ μ₂ : ℝˣ →* ℂˣ) (s : ℂ) : ℂ :=
  tateLFactor μ₁ s * tateLFactor μ₂ s

/-- The `ε`-factor of `π(μ₁, μ₂)` of `GL(2, ℝ)` for `ψ_u(x) = e^{2πiux}`:
`ε(s, π, ψ_u) = ε(s, μ₁, ψ_u) ε(s, μ₂, ψ_u)`.
See more: jacquet-langlands-gl2, §5, p.96-97, prose.
Catalogue: nt-def-local-l-function-and-epsilon-factor-of-a-representation-of-g-2. -/
def principalEpsilonFactor (μ₁ μ₂ : ℝˣ →* ℂˣ) (u : ℝˣ) (s : ℂ) : ℂ :=
  tateEpsilonFactor μ₁ u s * tateEpsilonFactor μ₂ u s

/-- The `ε`-factor of `π(ω)` of `GL(2, ℝ)` for `ψ_u(x) = e^{2πiux}`:
`ε(s, π(ω), ψ_u) = λ(ℂ/ℝ, ψ_u) ε(s, ω, ψ_{ℂ/ℝ})`, with `ψ_{ℂ/ℝ}(z) = ψ_u(z + z̄) = e^{4πi Re(uz)}`
and the Langlands constant `λ(ℂ/ℝ, ψ_u) = i sgn u`.
See more: jacquet-langlands-gl2, §5, p.96-97, prose.
Catalogue: nt-def-local-l-function-and-epsilon-factor-of-a-representation-of-g-2. -/
def discreteEpsilonFactor (ω : ℂˣ →* ℂˣ) (u : ℝˣ) (s : ℂ) : ℂ :=
  Complex.tateEpsilonFactor ω (Units.map Complex.ofRealHom.toMonoidHom u) s *
    (Complex.I * (((u : ℝ) / |(u : ℝ)| : ℝ) : ℂ))

end Real.GLTwo

namespace Complex.GLTwo

/-- The `L`-factor of `π(μ₁, μ₂)` of `GL(2, ℂ)`: `L(s, π) = L(s, μ₁) L(s, μ₂)`.
See more: jacquet-langlands-gl2, p. 117, prose.
Catalogue: nt-def-local-l-function-and-epsilon-factor-of-a-representation-of-g. -/
def principalLFactor (μ₁ μ₂ : ℂˣ →* ℂˣ) (s : ℂ) : ℂ :=
  tateLFactor μ₁ s * tateLFactor μ₂ s

/-- The `ε`-factor of `π(μ₁, μ₂)` of `GL(2, ℂ)` for `ψ_w(z) = e^{4πi Re(wz)}`:
`ε(s, π, ψ_w) = ε(s, μ₁, ψ_w) ε(s, μ₂, ψ_w)`.
See more: jacquet-langlands-gl2, p. 117, prose.
Catalogue: nt-def-local-l-function-and-epsilon-factor-of-a-representation-of-g. -/
def principalEpsilonFactor (μ₁ μ₂ : ℂˣ →* ℂˣ) (w : ℂˣ) (s : ℂ) : ℂ :=
  tateEpsilonFactor μ₁ w s * tateEpsilonFactor μ₂ w s

end Complex.GLTwo
