/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# A closed curve transverse to the rays from a point is a radial graph

Let `c` be a smooth closed curve of period `2π` in the plane which turns around a point `a` with
its parameter, in the sense that `(c θ - a) e^{-iθ}` has positive real part, and which is
transverse to the rays from `a`, in the sense that `det (c θ - a, c' θ) > 0`.  Then the angle
`α θ = θ + arg ((c θ - a) e^{-iθ})` of `c θ` seen from `a` is a diffeomorphism of the line that
commutes with the translation by `2π`, and the curve is the graph in polar coordinates about `a`
of the smooth positive function `‖c - a‖ ∘ α⁻¹` of period `2π`.

## Main results

* `Skein.KCF.exists_radial_of_transverse`: the curve is a radial graph about `a`.
-/

open Set
open scoped ContDiff

namespace Skein.KCF

/-- **A closed curve transverse to the rays from a point is a radial graph.**  Let `c` be a
smooth closed curve of period `2π` in the plane and `a` a point such that `(c θ - a) e^{-iθ}` has
positive real part and `det (c θ - a, c' θ) > 0`.  Then the image of the curve is
`{a + R ψ e^{iψ}}` for a smooth positive function `R` of period `2π`. -/
theorem exists_radial_of_transverse {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ θ, c (θ + 2 * Real.pi) = c θ) {a : ℂ}
    (hre : ∀ θ : ℝ, 0 < ((c θ - a) * Complex.exp (-(θ * Complex.I))).re)
    (htr : ∀ θ : ℝ, 0 < ((starRingEnd ℂ) (c θ - a) * deriv c θ).im) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ ψ, R (ψ + 2 * Real.pi) = R ψ) ∧ (∀ ψ, 0 < R ψ) ∧
      range c = range fun ψ : ℝ => a + (R ψ : ℂ) * Complex.exp (ψ * Complex.I) := by
  -- the curve seen from `a` and turned back by the angle `θ`
  set w : ℝ → ℂ := fun θ => (c θ - a) * Complex.exp (-(θ * Complex.I)) with hw
  have hwslit : ∀ θ, w θ ∈ Complex.slitPlane := fun θ =>
    Complex.mem_slitPlane_iff.2 (Or.inl (hre θ))
  have hne : ∀ θ, c θ - a ≠ 0 := fun θ h => by
    have h1 := hre θ
    rw [h, zero_mul] at h1
    simp at h1
  have hwper : ∀ θ, w (θ + 2 * Real.pi) = w θ := by
    intro θ
    simp only [hw]
    rw [hper]
    congr 1
    have h1 : -(((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        -((θ : ℂ) * Complex.I) - 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h1, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hexpd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Complex.exp (-((θ : ℂ) * Complex.I)))
      (Complex.exp (-((θ : ℂ) * Complex.I)) * (-Complex.I)) θ := by
    intro θ
    have h3 : HasDerivAt (fun θ : ℝ => -((θ : ℂ) * Complex.I)) (-Complex.I) θ := by
      have h := (hasDerivAt_id' θ).ofReal_comp.mul_const (-Complex.I)
      have h' : HasDerivAt (fun θ : ℝ => -((θ : ℂ) * Complex.I))
          (-(((1 : ℝ) : ℂ) * Complex.I)) θ := by
        simpa only [mul_neg] using h
      exact h'.congr_deriv (by simp)
    exact h3.cexp
  have hwd : ∀ θ, HasDerivAt w
      ((deriv c θ - Complex.I * (c θ - a)) * Complex.exp (-((θ : ℂ) * Complex.I))) θ := by
    intro θ
    have h1 : HasDerivAt c (deriv c θ) θ := (hc.differentiable (by simp) θ).hasDerivAt
    exact ((h1.sub_const a).mul (hexpd θ)).congr_deriv (by ring)
  have hwsm : ContDiff ℝ ∞ w := by
    refine (hc.sub contDiff_const).mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp ?_)
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).neg
  -- the angle of the curve seen from `a`
  set α : ℝ → ℝ := fun θ => θ + (Complex.log (w θ)).im with hα
  have hαd : ∀ θ, HasDerivAt α
      (((starRingEnd ℂ) (c θ - a) * deriv c θ).im / Complex.normSq (c θ - a)) θ := by
    intro θ
    have h1 := (hwd θ).clog_real (hwslit θ)
    have h2 : HasDerivAt (fun t => (Complex.log (w t)).im)
        (((deriv c θ - Complex.I * (c θ - a)) * Complex.exp (-((θ : ℂ) * Complex.I)) /
          w θ).im) θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ h1
    refine ((hasDerivAt_id' θ).add h2).congr_deriv ?_
    have he : Complex.exp (-((θ : ℂ) * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
    have h4 : (deriv c θ - Complex.I * (c θ - a)) * Complex.exp (-((θ : ℂ) * Complex.I)) / w θ =
        deriv c θ / (c θ - a) - Complex.I := by
      simp only [hw]
      field_simp [hne θ]
    have hN : Complex.normSq (c θ - a) ≠ 0 := fun h => hne θ (Complex.normSq_eq_zero.1 h)
    rw [h4, Complex.sub_im, Complex.div_im, Complex.I_im, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    field_simp
    ring
  have hαpos : ∀ θ, 0 < deriv α θ := fun θ => by
    rw [(hαd θ).deriv]
    exact div_pos (htr θ) (Complex.normSq_pos.2 (hne θ))
  have hαmono : StrictMono α := strictMono_of_deriv_pos hαpos
  have hαcont : Continuous α := continuous_iff_continuousAt.2 fun θ => (hαd θ).continuousAt
  have hαsmooth : ContDiff ℝ ∞ α := by
    refine contDiff_id.add (contDiff_iff_contDiffAt.2 fun θ => ?_)
    have hlog : ContDiffAt ℝ ∞ Complex.log (w θ) :=
      (Complex.contDiffAt_log (hwslit θ)).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp θ (hlog.comp θ hwsm.contDiffAt)
  have hαbound : ∀ θ, |α θ - θ| < Real.pi / 2 := fun θ => by
    simp only [hα, add_sub_cancel_left, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre θ))
  have hαsurj : Function.Surjective α := by
    refine hαcont.surjective ?_ ?_
    · refine Filter.tendsto_atTop_mono (fun θ => ?_)
        (Filter.tendsto_atTop_add_const_right _ (-(Real.pi / 2)) Filter.tendsto_id)
      have := abs_lt.1 (hαbound θ)
      simp only [id]
      linarith
    · refine Filter.tendsto_atBot_mono (fun θ => ?_)
        (Filter.tendsto_atBot_add_const_right _ (Real.pi / 2) Filter.tendsto_id)
      have := abs_lt.1 (hαbound θ)
      simp only [id]
      linarith
  have hαper : ∀ θ, α (θ + 2 * Real.pi) = α θ + 2 * Real.pi := fun θ => by
    simp only [hα, hwper]
    ring
  -- the inverse of the angle
  set e : ℝ ≃o ℝ := hαmono.orderIsoOfSurjective α hαsurj with he
  have hαγ : ∀ ψ, α (e.symm ψ) = ψ := e.apply_symm_apply
  have hγα : ∀ θ, e.symm (α θ) = θ := e.symm_apply_apply
  have hγsmooth : ContDiff ℝ ∞ e.symm := by
    refine contDiff_iff_contDiffAt.2 fun ψ => ?_
    exact e.toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv (n := ∞)
      (f₀' := deriv α (e.symm ψ)) (a := ψ) (hαpos _).ne' (mem_univ _)
      (hαsmooth.differentiable (by simp) _).hasDerivAt hαsmooth.contDiffAt
  have hγper : ∀ ψ, e.symm (ψ + 2 * Real.pi) = e.symm ψ + 2 * Real.pi := fun ψ => by
    apply hαmono.injective
    rw [hαγ, hαper, hαγ]
  -- the curve in polar coordinates about `a`
  have hpolar : ∀ θ, c θ = a + (‖c θ - a‖ : ℂ) * Complex.exp (α θ * Complex.I) := by
    intro θ
    have h1 : (‖w θ‖ : ℂ) * Complex.exp ((w θ).arg * Complex.I) = w θ :=
      Complex.norm_mul_exp_arg_mul_I _
    have h2 : ‖w θ‖ = ‖c θ - a‖ := by
      have h5 : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [hw]
      rw [norm_mul, h5, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h3 : c θ - a = w θ * Complex.exp (θ * Complex.I) := by
      simp only [hw]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have h4 : ((α θ : ℝ) : ℂ) * Complex.I = (w θ).arg * Complex.I + θ * Complex.I := by
      simp only [hα, Complex.log_im]
      push_cast
      ring
    calc c θ = a + (c θ - a) := by ring
      _ = a + (‖w θ‖ : ℂ) * Complex.exp ((w θ).arg * Complex.I) * Complex.exp (θ * Complex.I) := by
        rw [h1, ← h3]
      _ = a + (‖c θ - a‖ : ℂ) * Complex.exp (α θ * Complex.I) := by
        rw [h2, mul_assoc, ← Complex.exp_add, h4]
  refine ⟨fun ψ => ‖c (e.symm ψ) - a‖, contDiff_iff_contDiffAt.2 fun ψ => ?_, fun ψ => ?_,
    fun ψ => norm_pos_iff.2 (hne _), ?_⟩
  · exact ((hc.comp hγsmooth).sub contDiff_const).contDiffAt.norm ℝ (hne _)
  · simp only
    rw [hγper, hper]
  · ext z
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨α θ, ?_⟩
      simp only
      rw [hγα]
      exact (hpolar θ).symm
    · rintro ⟨ψ, rfl⟩
      have h := hpolar (e.symm ψ)
      rw [hαγ] at h
      exact ⟨e.symm ψ, h⟩

end Skein.KCF
