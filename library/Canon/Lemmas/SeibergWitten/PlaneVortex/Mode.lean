/-
The variation of a vortex under translations is not zero.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Kernel

/-!
# The translation mode

The variation of a vortex of degree one under translations is not zero, and it spans the zero modes.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.integral_norm_sq_translationMode_pos`: it is not zero.
* `SeibergWitten.PlaneVortex.IsVortex.exists_basis_zeroModes`: it spans the zero modes.
-/

open Complex MeasureTheory

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ}

/-- **The translation mode of a vortex of degree one is not zero.** -/
theorem IsVortex.integral_norm_sq_translationMode_pos (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) : 0 < ∫ z, ‖translationMode κ q α z‖ ^ 2 := by
  have hm := h.contDiff_translationMode.continuous
  refine lt_of_le_of_ne (integral_nonneg fun z => sq_nonneg _) fun h0 => ?_
  have h1 : (fun z => ‖translationMode κ q α z‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq volume (hm.norm.pow 2) continuous_zero).1
      ((integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _)
        ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1
          (h.memLp_translationMode hκ))).1 h0.symm)
  have h2 : ∀ z, κ * (1 - ‖α z‖ ^ 2) = 0 := fun z => by
    have h3 : translationMode κ q α z = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h1 z))
    have h4 : I * √(κ / 2) * (1 - (‖α z‖ : ℂ) ^ 2) = 0 := congrArg (fun v => v 0) h3
    have h5 : (√(κ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
    have h6 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero I_ne_zero h5)
    rw [show (1 - ‖α z‖ ^ 2 : ℝ) = 0 by exact_mod_cast h6, mul_zero]
  rw [funext h2, integral_zero] at hd
  linarith [Real.pi_pos]

/-- **The zero modes of a vortex of degree one** are the multiples of its variation under
translations. -/
theorem IsVortex.exists_basis_zeroModes (h : IsVortex κ q α) (hκ : 0 < κ)
    (hd : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi) :
    ∃ m : Module.Basis (Fin 1) ℂ (zeroModes κ q α),
      (m 0 : ℂ → EuclideanSpace ℂ (Fin 2)) = translationMode κ q α := by
  let e : zeroModes κ q α := ⟨translationMode κ q α, h.contDiff_translationMode,
    h.memLp_translationMode hκ, h.linearised_translationMode hκ.le⟩
  have he : e ≠ 0 := fun he => by
    have h1 := h.integral_norm_sq_translationMode_pos hκ hd
    simp [show translationMode κ q α = 0 from congrArg Subtype.val he] at h1
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => e) := fun f _ => by
    obtain ⟨a, ha⟩ := h.ae_eq_smul_translationMode hκ hd f.2.2.1 fun y hy hyc => by
      rw [← integral_inner_linearised h.contDiff_connection h.contDiff_section f.2.1 hy (.inr hyc)]
      simp [f.2.2.2]
    have h1 : (f : ℂ → EuclideanSpace ℂ (Fin 2)) = a • translationMode κ q α :=
      (Continuous.ae_eq_iff_eq volume f.2.1.continuous
        (h.contDiff_translationMode.continuous.const_smul a)).1 ha
    rw [Set.range_const, Submodule.mem_span_singleton]
    exact ⟨a, Subtype.ext h1.symm⟩
  exact ⟨.mk (.of_subsingleton 0 he) hspan, by simp [e]⟩

end SeibergWitten.PlaneVortex
