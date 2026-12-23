/-
The decay of vortices away from their zeros, uniformly for all vortices of one degree.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Decay
import Canon.Lemmas.SeibergWitten.PlaneVortex.Existence

/-!
# Uniform decay of vortices

The norm of a vortex tends to one exponentially in the distance from its zeros, with constants that
depend on the degree only: it is bounded below by a product of vortices of degree one.

## Main results

* `SeibergWitten.PlaneVortex.exists_one_sub_norm_sq_le`: the decay.
-/

open Complex StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ}

/-- **Uniform decay** of vortices away from their zeros. -/
theorem exists_one_sub_norm_sq_le (hκ : 0 < κ) (m : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ {q α u : ℂ → ℂ} {P : Polynomial ℂ}, IsVortex κ q α → P.Monic → P.natDegree = m →
      ContDiff ℝ ∞ u → (∀ z, α z = P.eval z * exp (u z)) → ∀ z,
        1 - ‖α z‖ ^ 2 ≤ (P.roots.map fun a => C * Real.exp (-c * ‖z - a‖)).sum := by
  obtain ⟨f, hf, -, h₁⟩ := exists_isVortex_radial (κ := κ / (m + 1)) (by positivity) 1
  simp only [pow_one] at h₁
  obtain ⟨c, hc, -, hC⟩ := h₁.exists_decay (by positivity)
  obtain ⟨C, hC⟩ := hC 0
  refine ⟨c, C, hc, ?_, fun {q α u P} h hP hm hu hα z => ?_⟩
  · have h2 := (norm_nonneg _).trans (hC 0)
    rwa [norm_zero, mul_zero, Real.exp_zero, mul_one] at h2
  subst hm
  obtain ⟨g, hg, h', hle⟩ := exists_isVortex_eval_of_isVortex hκ hP hf h₁
  obtain ⟨φ, -, hφ, -⟩ := h'.exists_gauge hκ h hP.ne_zero (u := fun z => g z) (u' := u)
    (ofRealCLM.contDiff.comp hg) hu (fun z => by rw [ofReal_exp]) hα
  have h2 : ‖α z‖ = ‖P.eval z * Real.exp (g z)‖ := by
    rw [hφ, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul]
  rw [h2]
  refine (hle z).trans (Multiset.sum_map_le_sum_map _ _ fun a _ => ?_)
  have h3 := hC (z - a)
  rw [norm_iteratedFDeriv_zero] at h3
  exact (le_abs_self _).trans h3

end SeibergWitten.PlaneVortex
