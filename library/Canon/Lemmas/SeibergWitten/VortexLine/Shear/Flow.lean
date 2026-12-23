/-
Solutions in a tube along the flow.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeSolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Solutions along the flow of a shear

## Main definition

* `SeibergWitten.VortexLine.shearFlow`: the flow of the linear vector field `c z̄`.

## Main result

* `SeibergWitten.VortexLine.IsTubeSolution.abs_norm_sq_sub_le`: along the flow the norm of the
  section changes slowly.
-/

open Complex Set Metric SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The derivative of a family along a curve. -/
theorem hasDerivAt_family_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℝ → ℂ → V} {γ : ℝ → ℂ} {t τ : ℝ} {v : ℂ}
    (hx : DifferentiableAt ℝ (fun p : ℝ × ℂ => x p.1 p.2) (t + τ, γ τ)) (hγ : HasDerivAt γ v τ) :
    HasDerivAt (fun τ => x (t + τ) (γ τ))
      (deriv (fun t' => x t' (γ τ)) (t + τ) + fderiv ℝ (x (t + τ)) (γ τ) v) τ := by
  have h1 : deriv (fun t' => x t' (γ τ)) (t + τ) =
      fderiv ℝ (fun p : ℝ × ℂ => x p.1 p.2) (t + τ, γ τ) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, γ τ)) (t + τ) hx.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))).deriv
  have h2 : fderiv ℝ (x (t + τ)) (γ τ) v =
      fderiv ℝ (fun p : ℝ × ℂ => x p.1 p.2) (t + τ, γ τ) (0, v) :=
    congrArg (fun L : ℂ →L[ℝ] V => L v) (HasFDerivAt.comp (γ τ) hx.hasFDerivAt
      (hasFDerivAt_prodMk_right (t + τ) (γ τ))).fderiv
  rw [h1, h2, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  exact HasFDerivAt.comp_hasDerivAt (f := fun τ => (t + τ, γ τ)) τ hx.hasFDerivAt
    (((hasDerivAt_id τ).const_add t).prodMk hγ)

/-- The flow of the linear vector field `c z̄`. -/
def shearFlow (c τ : ℝ) (z : ℂ) : ℂ := Real.cosh (c * τ) * z + Real.sinh (c * τ) * conj z

variable {κ K ρ d c t τ : ℝ} {s : ℝ → ℂ → ℝ} {q α b : ℝ → ℂ → ℂ} {z : ℂ}

theorem hasDerivAt_shearFlow (c τ : ℝ) (z : ℂ) :
    HasDerivAt (fun τ => shearFlow c τ z) (c * conj (shearFlow c τ z)) τ := by
  have h0 : HasDerivAt (fun τ => c * τ) c τ := by simpa using (hasDerivAt_id τ).const_mul c
  refine ((h0.cosh.ofReal_comp.mul_const z).add (h0.sinh.ofReal_comp.mul_const
    (conj z))).congr_deriv ?_
  rw [shearFlow, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_conj]
  push_cast
  ring

theorem re_shearFlow (c τ : ℝ) (z : ℂ) : (shearFlow c τ z).re = Real.exp (c * τ) * z.re := by
  rw [shearFlow, add_re, re_ofReal_mul, re_ofReal_mul, conj_re, ← add_mul, Real.cosh_add_sinh]

theorem im_shearFlow (c τ : ℝ) (z : ℂ) : (shearFlow c τ z).im = Real.exp (-(c * τ)) * z.im := by
  rw [shearFlow, add_im, im_ofReal_mul, im_ofReal_mul, conj_im, mul_neg, ← sub_eq_add_neg,
    ← sub_mul, Real.cosh_sub_sinh]

theorem norm_shearFlow_le (hc : 0 ≤ c) (τ : ℝ) (z : ℂ) :
    ‖shearFlow c τ z‖ ≤ Real.exp (c * |τ|) * ‖z‖ := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_conj, norm_real, norm_real, ← add_mul, ← Real.cosh_add_sinh,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), Real.abs_sinh,
    ← Real.cosh_abs (c * τ), abs_mul, abs_of_nonneg hc]

/-- The norm of the section changes along the flow as fast as the derivative of the second part of
the spinor allows. -/
theorem IsTubeSolution.abs_inner_le {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (h : IsTubeSolution κ K ρ d ν μ s q α b) (t : ℝ) (hz : ‖z‖ < d) :
    |inner ℝ (α t z) (deriv (fun t' => α t' z) t + fderiv ℝ (α t) z (flow (ν t) (μ t) z))| ≤
      ‖α t z‖ * ‖del (q t) (b t) z‖ := by
  have h1 := h.deriv_first t z hz
  set D := deriv (fun t' => α t' z) t + fderiv ℝ (α t) z (flow (ν t) (μ t) z)
  have h2 : D = -(I * del (q t) (b t) z) + I * s t z * α t z := by
    rw [← h1]
    linear_combination (D - I * s t z * α t z) * I_sq
  have h3 : inner ℝ (α t z) D = inner ℝ (α t z) (-(I * del (q t) (b t) z)) := by
    rw [h2, inner_add_right, add_eq_left, Complex.inner]
    simp
    ring
  rw [h3]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_neg, norm_mul, norm_I, one_mul]

/-- Along the flow the norm of the section changes slowly. -/
theorem IsTubeSolution.abs_norm_sq_sub_le (hc : 0 ≤ c) (hK : K / ρ ^ 2 ≤ 1)
    (h : IsTubeSolution κ K ρ d (fun _ => 0) (fun _ => c) s q α b)
    (hz : Real.exp (c * |τ|) * ‖z‖ < d) :
    |‖α (t + τ) (shearFlow c τ z)‖ ^ 2 - ‖α t z‖ ^ 2| ≤ 4 * K * |τ| := by
  have ho : IsOpen {p : ℝ × ℂ | ‖p.2‖ < d} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hd {τ' : ℝ} (hτ' : τ' ∈ uIcc 0 τ) : ‖shearFlow c τ' z‖ < d := by
    refine ((norm_shearFlow_le hc τ' z).trans ?_).trans_lt hz
    have h1 : |τ'| ≤ |τ| := by simpa using abs_sub_left_of_mem_uIcc hτ'
    gcongr
  have h1 {τ' : ℝ} (hτ' : τ' ∈ uIcc 0 τ) := hasDerivAt_family_comp (t := t)
    ((h.contDiffOn_first.contDiffAt (ho.mem_nhds (hd hτ'))).differentiableAt (by simp))
    (hasDerivAt_shearFlow c τ' z)
  have h2 {τ' : ℝ} (hτ' : τ' ∈ uIcc 0 τ) : |2 * inner ℝ (α (t + τ') (shearFlow c τ' z))
      (deriv (fun t' => α t' (shearFlow c τ' z)) (t + τ') + fderiv ℝ (α (t + τ')) (shearFlow c τ' z)
        (c * conj (shearFlow c τ' z)))| ≤ 4 * K := by
    have h3 := h.abs_inner_le (t + τ') (hd hτ')
    have h4 := h.norm_first_sq_le (t + τ') _ (hd hτ')
    have h5 := (h.norm_second_deriv_le (t + τ') _ (hd hτ')).1
    rw [show flow 0 (c : ℂ) (shearFlow c τ' z) = c * conj (shearFlow c τ' z) by simp [flow]] at h3
    rw [abs_mul, abs_two]
    have h6 : ‖α (t + τ') (shearFlow c τ' z)‖ ≤ 2 := by
      nlinarith [norm_nonneg (α (t + τ') (shearFlow c τ' z))]
    have h7 := mul_le_mul h6 h5 (norm_nonneg _) zero_le_two
    linarith
  have h3 := (convex_uIcc 0 τ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ' hτ' => (h1 hτ').norm_sq.hasDerivWithinAt) (fun τ' hτ' => h2 hτ') left_mem_uIcc
    right_mem_uIcc
  simpa [shearFlow] using h3

end SeibergWitten.VortexLine
