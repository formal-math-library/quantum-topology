/-
The radial vortices of degree one.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.PowerVortex

/-!
# The radial vortex of degree one

There is a vortex `(q, z exp g)` with radial `g`. Its curvature has the integral `2π`. It is bounded
with all its derivatives, and the variation under translations decays exponentially.

## Main results

* `SeibergWitten.VortexLine.exists_isProfile`: existence.
* `SeibergWitten.VortexLine.IsProfile.integral_eq`: the integral of the curvature.
* `SeibergWitten.VortexLine.IsProfile.exists_bound`: bounds for all derivatives.
* `SeibergWitten.VortexLine.IsProfile.isDecaying_translationMode`: the variation under translations.
-/

open Asymptotics Complex Filter MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {g : ℂ → ℝ}

/-- **Existence** of the radial vortex of degree one. -/
theorem exists_isProfile (hκ : 0 < κ) : ∃ g, IsProfile κ g := by
  obtain ⟨g, hg, hr, h⟩ := exists_isVortex_radial hκ 1
  simp only [pow_one] at h
  exact ⟨g, hg, hr, h⟩

theorem profileSection_eq_pow (g : ℂ → ℝ) : profileSection g = fun z => z ^ 1 * Real.exp (g z) :=
  funext fun z => by rw [profileSection, pow_one]

namespace IsProfile

variable (hg : IsProfile κ g) (hκ : 0 < κ)
include hg hκ

/-- **The integral of the curvature** of a vortex of degree one. -/
theorem integral_eq : ∫ z, κ * (1 - ‖profileSection g z‖ ^ 2) = 2 * Real.pi := by
  obtain ⟨P, u, hP, hu, hα, h⟩ := hg.isVortex.exists_eq_mul_exp hκ
  suffices h1 : P.natDegree = 1 by rw [h, h1, Nat.cast_one, mul_one]
  have h0 : P.coeff 0 = 0 := by simpa [profileSection, P.coeff_zero_eq_eval_zero] using hα 0
  obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h0
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP.ne_zero
  have hQ : (fun z => Q.eval z * exp (u z)) = fun z => (Real.exp (g z) : ℂ) := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (Q.continuous.mul hu.continuous.cexp)
      (continuous_ofReal.comp hg.contDiff.continuous.rexp) fun z hz => ?_
    have h1 := hα z
    rw [profileSection, Polynomial.eval_mul, Polynomial.eval_X, mul_assoc] at h1
    exact (mul_left_cancel₀ hz h1).symm
  have h1 : Q.degree = 0 := by
    by_contra h1
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q h1
    have h2 := congrFun hQ z
    rw [hz, zero_mul] at h2
    exact (ofReal_ne_zero.2 (Real.exp_ne_zero _)) h2.symm
  rw [Polynomial.natDegree_X_mul hQ0, Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h1.le]

/-- **All derivatives of the vortex** are bounded. -/
theorem exists_bound (n : ℕ) : ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n (realConnection g) z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ n (profileSection g) z‖ ≤ C := by
  have h := hg.isVortex
  rw [profileSection_eq_pow] at h ⊢
  exact exists_bound_pow hκ hg.contDiff h n

/-- **The variation of the vortex under translations** decays exponentially. -/
theorem isDecaying_translationMode :
    IsDecaying fun _ => translationMode κ (realConnection g) (profileSection g) := by
  have h := hg.isVortex
  rw [profileSection_eq_pow] at h ⊢
  exact isDecaying_translationMode_pow hκ hg.contDiff h

end IsProfile

end SeibergWitten.VortexLine
