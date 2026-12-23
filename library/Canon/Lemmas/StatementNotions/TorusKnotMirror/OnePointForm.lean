/-
The disc amplitude and the form `log Y dX / X` of a torus-knot mirror curve.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirrorCurve
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# The disc amplitude and `log Y dX / X`

On the curve `Q log Y = log V + γ log X` and, in the coordinate `η = X^(1/Q)`, `dX / X = Q dη / η`.
Hence the integrand of the disc amplitude is `Q d log Y` with its polar part `γ Q dη / η` taken
away: the disc amplitude is the regularised integral of `log Y dX / X`.

## Main results

* `StatementNotions.TorusKnotMirror.logDeriv_mirrorV_mul_deriv_eq`: the identity of differentials.
-/

noncomputable section

namespace StatementNotions.TorusKnotMirror

open Filter GromovWitten.TorusKnotBrane
open scoped Topology

/-- The logarithmic derivative of a monomial `U^m V^l` on the curve. -/
theorem logDeriv_monomial (m l : ℤ) {q U : ℂ} (h0 : U ≠ 0) (h1 : 1 + U ≠ 0)
    (h2 : 1 + q * U ≠ 0) :
    logDeriv (fun t => t ^ m * mirrorV q t ^ l) U = m / U + l * logDeriv (mirrorV q) U := by
  have hV : mirrorV q U ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (mirrorV q) U := by
    unfold mirrorV
    fun_prop (disch := assumption)
  rw [logDeriv_mul (f := fun t => t ^ m) (g := fun t => mirrorV q t ^ l) U
    (zpow_ne_zero _ h0) (zpow_ne_zero _ hV) (differentiableAt_zpow.2 (Or.inl h0))
    (hd.zpow (Or.inl hV)), logDeriv_zpow, logDeriv_fun_zpow hd]

/-- Along a coordinate `ρ` near `(0, -1)` one has `d log V = Q d log Y - γ Q dη / η`, so the disc
amplitude, whose integrand this is, is the integral of `log Y dX / X` less its logarithmic
part. -/
theorem logDeriv_mirrorV_mul_deriv_eq {P : ℤ} {Q : ℕ} {γ δ : ℤ} {q : ℂ} {ρ : ℂ → ℂ}
    (hdet : (Q : ℤ) * δ - P * γ = 1) (hρ : IsMirrorCoordinate P Q q ρ) :
    ∀ᶠ η in 𝓝[≠] (0 : ℂ), logDeriv (mirrorV q) (ρ η) * deriv ρ η =
      Q * (logDeriv (fun t => t ^ γ * mirrorV q t ^ δ) (ρ η) * deriv ρ η) - γ * Q / η := by
  obtain ⟨-, han, h0, hder, hX⟩ := hρ
  have hle : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hρ0 : ∀ᶠ η in 𝓝[≠] (0 : ℂ), ρ η ≠ 0 := by
    simpa [h0] using han.differentiableAt.hasDerivAt.eventually_ne (c := ρ 0) hder
  have hc : ∀ a : ℂ, ∀ᶠ η in 𝓝[≠] (0 : ℂ), 1 + a * ρ η ≠ 0 := fun a =>
    hle <| (continuousAt_const.add (continuousAt_const.mul han.continuousAt)).eventually_ne
      (show 1 + a * ρ 0 ≠ 0 by simp [h0])
  filter_upwards [hle han.eventually_analyticAt, hle hX.eventually_nhds, hρ0, hc 1, hc q,
    eventually_mem_nhdsWithin] with η hη hXη hU h1 h2 (hne : η ≠ 0)
  rw [one_mul] at h1
  have hV : mirrorV q (ρ η) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hd : DifferentiableAt ℂ (fun t => t ^ (Q : ℤ) * mirrorV q t ^ P) (ρ η) := by
    refine (differentiableAt_zpow.2 (Or.inl hU)).mul (DifferentiableAt.zpow ?_ (Or.inl hV))
    unfold mirrorV
    fun_prop (disch := assumption)
  have he : ((fun t => t ^ (Q : ℤ) * mirrorV q t ^ P) ∘ ρ) =ᶠ[𝓝 η] fun t => t ^ Q :=
    hXη.mono fun t ht => by simpa [mirrorX, Function.comp] using ht
  have hlog : logDeriv (fun t => t ^ (Q : ℤ) * mirrorV q t ^ P) (ρ η) * deriv ρ η =
      (Q : ℂ) / η := by
    rw [← logDeriv_comp hd hη.differentiableAt, logDeriv_apply, he.deriv_eq, he.eq_of_nhds,
      ← logDeriv_apply, logDeriv_pow]
  rw [logDeriv_monomial _ _ hU h1 h2] at hlog ⊢
  have hdetC : (Q : ℂ) * δ - (P : ℂ) * γ = 1 := by exact_mod_cast hdet
  rw [Int.cast_natCast] at hlog
  rw [mul_div_assoc, ← hlog]
  linear_combination (-(logDeriv (mirrorV q) (ρ η) * deriv ρ η)) * hdetC

end StatementNotions.TorusKnotMirror
