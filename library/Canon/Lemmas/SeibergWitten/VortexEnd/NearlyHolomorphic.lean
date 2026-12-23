/-
Monic polynomials over a half-cylinder whose coefficients are nearly holomorphic.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Basic

/-!
# Nearly holomorphic polynomials

Near an elliptic orbit the zeros of a solution of the Seiberg-Witten equations are in each disc
across the orbit described by a monic polynomial. Its coefficients are nearly holomorphic functions
on the cylinder over the orbit.

## Main definitions

* `SeibergWitten.VortexEnd.IsNearlyHolomorphic`: these polynomials.
-/

open Complex Polynomial StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The monic polynomials `Q b` of degree `m` over the cylinder `{S < re b}` with period `i τ` are
nearly holomorphic in `b`, up to `η`. They turn with the fibres. -/
structure IsNearlyHolomorphic (τ φ S η : ℝ) (m : ℕ) (Q : ℂ → ℂ[X]) : Prop where
  monic (b : ℂ) (hb : S < b.re) : (Q b).Monic ∧ (Q b).natDegree = m
  contDiffOn (j : ℕ) : ContDiffOn ℝ 1 (fun b => (Q b).coeff j) {b | S < b.re}
  coeff_add (j : ℕ) (b : ℂ) (hb : S < b.re) :
    (Q (b + τ * I)).coeff j * exp (m * φ * I) = exp (j * φ * I) * (Q b).coeff j
  norm_wirtingerBar_le (j : ℕ) (b : ℂ) (hb : S < b.re) :
    ‖wirtingerBar (fun b => (Q b).coeff j) b‖ ≤ η
  exists_norm_le (j : ℕ) : ∃ B, ∀ b : ℂ, S < b.re → ‖(Q b).coeff j‖ ≤ B

end SeibergWitten.VortexEnd
