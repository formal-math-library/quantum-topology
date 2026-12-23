/-
Chebyshev-Frobenius maps on the classes of simple closed curves of a surface.
-/
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadLink
import Canon.Lemmas.Skein.CurveClassInterior
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Chebyshev-Frobenius maps and simple closed curves

A simple closed curve of a surface given as an injective map of the circle, smooth and regular as
a function of the angle, has a parametrisation of period `1`.  A Chebyshev-Frobenius map of
degree `N` between skein algebras of the surface sends the class of the curve to the Chebyshev
polynomial `T_N` evaluated at its class.

## Main results

* `Skein.exists_periodic_of_circle`: the parametrisation of period `1`.
* `Skein.IsChebyshevFrobenius.map_curveClass`: the value of a Chebyshev-Frobenius map on the
  class of a simple closed curve.
-/

open scoped Manifold ContDiff
open Polynomial Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A simple closed curve given on the circle, smooth and regular as a function of the angle,
is parametrised with period `1` by `t ↦ γ (exp (2 π t))`: this map is smooth, of period `1`,
regular, injective modulo the integers, and has the same image. -/
theorem circle_comp_exp_two_pi_mul (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) ∧
      Function.Periodic (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) t ≠ 0) ∧
      (∀ t t' : ℝ, γ (Circle.exp (2 * Real.pi * t)) = γ (Circle.exp (2 * Real.pi * t')) →
        ∃ k : ℤ, t' = t + k) ∧
      (range fun t : ℝ => γ (Circle.exp (2 * Real.pi * t))) = range γ := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  set f : ℝ → F := fun t => γ (Circle.exp t) with hf
  set m : ℝ → ℝ := fun t => (2 * Real.pi) • t with hm
  have hmd : ∀ t, HasFDerivAt m ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t := fun t =>
    (hasFDerivAt_id t).const_smul (2 * Real.pi)
  have hmsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ m :=
    ContDiff.contMDiff (contDiff_id.const_smul (2 * Real.pi) : ContDiff ℝ ∞ fun t : ℝ =>
      (2 * Real.pi) • t)
  refine ⟨hsm.comp hmsm, fun t => ?_, fun t h0 => ?_, fun t t' h => ?_, ?_⟩
  · change γ (Circle.exp ((2 * Real.pi) • (t + 1))) = γ (Circle.exp ((2 * Real.pi) • t))
    rw [smul_add, smul_eq_mul, smul_eq_mul, mul_one, Circle.exp_add_two_pi]
  · change mfderiv 𝓘(ℝ, ℝ) I (f ∘ m) t = 0 at h0
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I f (m t) := hsm.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m t := (hmd t).differentiableAt.mdifferentiableAt
    have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m t = (2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ := by
      rw [mfderiv_eq_fderiv]
      exact (hmd t).fderiv
    have key : ∀ v : ℝ, mfderiv 𝓘(ℝ, ℝ) I f (m t) v = 0 := fun v => by
      have h3 : mfderiv 𝓘(ℝ, ℝ) I (f ∘ m) t ((2 * Real.pi)⁻¹ • v) =
          mfderiv 𝓘(ℝ, ℝ) I f (m t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m t ((2 * Real.pi)⁻¹ • v)) :=
        mfderiv_comp_apply t h1 h2 _
      have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) m t ((2 * Real.pi)⁻¹ • v) = v := by
        rw [h5]
        change (2 * Real.pi) • ((2 * Real.pi)⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hpi, one_smul]
      rw [h4, h0] at h3
      exact h3.symm
    exact himm (m t) (ContinuousLinearMap.ext key)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj h)
    refine ⟨-k, ?_⟩
    have h4 : (2 * Real.pi) * t = (2 * Real.pi) * t' + k * (2 * Real.pi) := hk
    have h5 : (2 * Real.pi) * (t' - (t + (-k : ℤ))) = 0 := by
      push_cast
      linear_combination -h4
    have h6 := (mul_eq_zero.1 h5).resolve_left hpi
    linarith
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨θ / (2 * Real.pi), ?_⟩
      change γ (Circle.exp ((2 * Real.pi) • (θ / (2 * Real.pi)))) = _
      rw [smul_eq_mul, mul_div_cancel₀ _ hpi]

/-- A simple closed curve given on the circle, smooth and regular as a function of the angle,
has a parametrisation of period `1` that is smooth, regular and injective modulo the integers,
with the same image. -/
theorem exists_periodic_of_circle (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    ∃ c : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) I ∞ c ∧ Function.Periodic c 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I c t ≠ 0) ∧ (∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) ∧
      range c = range γ :=
  ⟨_, circle_comp_exp_two_pi_mul γ hinj hsm himm⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] {R : Type*} [CommRing R]

/-- **A Chebyshev-Frobenius map on a simple closed curve.**  A Chebyshev-Frobenius map of degree
`N` between the skein algebras of a surface sends the class of a simple closed curve, framed
vertically, to the Chebyshev polynomial `T_N` evaluated at the class of the curve. -/
theorem IsChebyshevFrobenius.map_curveClass {o : Manifold.Orientation I F} {ε ζ : Rˣ} {N : ℕ}
    {Ch : SkeinModule (thickenedOrientation o) R ε →ₗ[R] SkeinModule (thickenedOrientation o) R ζ}
    (h : IsChebyshevFrobenius N Ch) (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    Ch (curveClass o R ε (range γ)) = aeval (curveClass o R ζ (range γ)) (Chebyshev.C R N) := by
  obtain ⟨c, hc, hper, hcimm, hcinj, hrange⟩ := exists_periodic_of_circle γ hinj hsm himm
  have hcint : ∀ t, I.IsInteriorPoint (c t) := fun t => by
    obtain ⟨z, hz⟩ : c t ∈ range γ := hrange ▸ mem_range_self t
    exact hz ▸ hint z
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hc hper hcimm hcinj hcint
  rw [← hrange, curveClass_of_forall_isInteriorPoint o R ε (by rintro _ ⟨t, rfl⟩; exact hcint t),
    h 1 _ _ hb hK, thread, thread_eq_threadSum]
  exact threadSum_mk_cable_verticalBand o R ζ hc hper hcimm hcinj hcint _

end Skein
