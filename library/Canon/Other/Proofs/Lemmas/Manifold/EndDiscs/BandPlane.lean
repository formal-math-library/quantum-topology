import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A band as a punctured plane

The band coordinates `(t, s)` are those of the point `exp (2πi (t + i s))` of the punctured plane:
`s` increases towards the puncture. So a band is a smoothly embedded punctured plane, in which the
core is the unit circle.

## Main results

* `IsAnnularBand.comp_planeBandCoord`: the band read on the punctured plane has smooth values and
  bijective differentials; it is injective by `IsAnnularBand.injOn_comp_planeBandCoord`.
-/

noncomputable section

open Complex Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

/-- The point of the punctured plane with band coordinates `q`. -/
def planeBandPoint (q : ℝ × ℝ) : ℂ := exp (2 * π * I * (q.1 + q.2 * I))

/-- The band coordinates of a point of the punctured plane; the first is defined up to integers. -/
def planeBandCoord (z : ℂ) : ℝ × ℝ := (z.arg / (2 * π), -Real.log ‖z‖ / (2 * π))

lemma norm_planeBandPoint (q : ℝ × ℝ) : ‖planeBandPoint q‖ = Real.exp (-(2 * π * q.2)) := by
  rw [planeBandPoint, norm_exp]
  congr 1
  simp

lemma planeBandPoint_ne_zero (q : ℝ × ℝ) : planeBandPoint q ≠ 0 := exp_ne_zero _

lemma planeBandPoint_add_int (q : ℝ × ℝ) (m : ℤ) :
    planeBandPoint (q.1 + m, q.2) = planeBandPoint q := by
  rw [planeBandPoint, planeBandPoint, exp_eq_exp_iff_exists_int]
  exact ⟨m, by push_cast; ring⟩

lemma planeBandPoint_bandCoord {z : ℂ} (hz : z ≠ 0) : planeBandPoint (planeBandCoord z) = z := by
  conv_rhs => rw [← exp_log hz, ← re_add_im (log z)]
  rw [planeBandPoint, planeBandCoord, log_re, log_im]
  congr 1
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination -(Real.log ‖z‖ : ℂ) * I_sq

lemma planeBandCoord_snd {z : ℂ} : (planeBandCoord z).2 = -Real.log ‖z‖ / (2 * π) := rfl

lemma exists_planeBandCoord_planeBandPoint (q : ℝ × ℝ) :
    ∃ m : ℤ, planeBandCoord (planeBandPoint q) = (q.1 + m, q.2) := by
  have h := planeBandPoint_bandCoord (planeBandPoint_ne_zero q)
  have hs : (planeBandCoord (planeBandPoint q)).2 = q.2 := by
    rw [planeBandCoord_snd, norm_planeBandPoint, Real.log_exp]
    field_simp
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  refine ⟨m, Prod.ext ?_ hs⟩
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have h3 :
      ((planeBandCoord (planeBandPoint q)).1 : ℂ) + (planeBandCoord (planeBandPoint q)).2 * I =
      q.1 + q.2 * I + m := mul_left_cancel₀ h2 (by rw [hm]; ring)
  rw [hs] at h3
  simpa using congrArg re h3

/-- Near a point of the punctured plane the band coordinates differ by a locally constant integer
from a smooth map. -/
def planeBandCoordAt (z₀ z : ℂ) : ℝ × ℝ :=
  ((log (z / z₀)).im / (2 * π) + z₀.arg / (2 * π), -Real.log ‖z‖ / (2 * π))

lemma contDiffAt_planeBandCoordAt {z₀ : ℂ} (h : z₀ ≠ 0) :
    ContDiffAt ℝ ∞ (planeBandCoordAt z₀) z₀ := by
  refine ContDiffAt.prodMk ?_ ?_
  · have h1 : ContDiffAt ℝ ∞ (fun z ↦ log (z / z₀)) z₀ :=
      ((contDiffAt_log (by simp [div_self h])).restrict_scalars ℝ).comp z₀
        (contDiffAt_id.div_const z₀)
    exact ((imCLM.contDiff.contDiffAt.comp z₀ h1).div_const _).add contDiffAt_const
  · exact (((contDiffAt_norm ℝ h).log (norm_ne_zero_iff.2 h)).neg).div_const _

lemma planeBandPoint_bandCoordAt {z₀ z : ℂ} (h : z₀ ≠ 0) (hz : z ≠ 0) :
    planeBandPoint (planeBandCoordAt z₀ z) = z := by
  have e1 : exp (log (z / z₀) + log z₀) = z := by
    rw [exp_add, exp_log (div_ne_zero hz h), exp_log h, div_mul_cancel₀ z h]
  conv_rhs => rw [← e1, ← re_add_im (log (z / z₀) + log z₀)]
  rw [planeBandPoint, planeBandCoordAt]
  congr 1
  have hn : Real.log ‖z‖ = (log (z / z₀) + log z₀).re := by
    rw [add_re, log_re, log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hz)
      (norm_ne_zero_iff.2 h), sub_add_cancel]
  rw [hn, ← log_im z₀]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  simp only [add_im, add_re, ofReal_add]
  ring_nf
  simp only [I_sq]
  ring

namespace IsAnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : ℝ × ℝ → M}

/-- The band read on the punctured plane depends on the point alone. -/
lemma comp_planeBandCoord_planeBandPoint (he : IsAnnularBand I' e) (q : ℝ × ℝ) :
    e (planeBandCoord (planeBandPoint q)) = e q := by
  obtain ⟨m, hm⟩ := exists_planeBandCoord_planeBandPoint q
  rw [hm, he.apply_add_int]

lemma comp_planeBandCoord_eq (he : IsAnnularBand I' e) {z₀ z : ℂ} (h : z₀ ≠ 0) (hz : z ≠ 0) :
    e (planeBandCoord z) = e (planeBandCoordAt z₀ z) := by
  rw [← he.comp_planeBandCoord_planeBandPoint (planeBandCoordAt z₀ z),
    planeBandPoint_bandCoordAt h hz]

/-- The band read on the punctured plane is smooth with bijective differentials. -/
lemma comp_planeBandCoord (he : IsAnnularBand I' e) {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) I' ∞ (e ∘ planeBandCoord) z ∧
      Bijective (mfderiv 𝓘(ℝ, ℂ) I' (e ∘ planeBandCoord) z) := by
  have hev : e ∘ planeBandCoord =ᶠ[𝓝 z] e ∘ planeBandCoordAt z :=
    (isOpen_ne.eventually_mem hz).mono fun w hw ↦ he.comp_planeBandCoord_eq hz hw
  have hc := contDiffAt_planeBandCoordAt hz
  refine ⟨((he.contMDiff _).comp z hc.contMDiffAt).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp z (he.contMDiff.mdifferentiableAt (by simp))
    (hc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  refine (he.bijective_mfderiv _).comp ?_
  set L : ℂ →L[ℝ] ℝ × ℝ := fderiv ℝ (planeBandCoordAt z) z
  show Bijective L
  have hP : DifferentiableAt ℝ planeBandPoint (planeBandCoordAt z z) := by
    unfold planeBandPoint
    fun_prop
  have hid :
      (fderiv ℝ planeBandPoint (planeBandCoordAt z z)).comp L = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z hP (hc.differentiableAt (by simp))]
    refine Eq.trans (Filter.EventuallyEq.fderiv_eq ?_) fderiv_id
    exact (isOpen_ne.eventually_mem hz).mono fun w hw ↦ planeBandPoint_bandCoordAt hz hw
  have hi : Injective L := fun a b hab ↦ by
    simpa [hab] using (DFunLike.congr_fun hid a).symm.trans
      ((congrArg (fderiv ℝ planeBandPoint (planeBandCoordAt z z)) hab).trans
        (DFunLike.congr_fun hid b))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩

/-- The band read on the punctured plane is injective. -/
lemma injOn_comp_planeBandCoord (he : IsAnnularBand I' e) :
    InjOn (e ∘ planeBandCoord) {z | z ≠ 0} :=
  fun z hz w hw h ↦ by
    obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ _ h
    rw [← planeBandPoint_bandCoord hz, ← planeBandPoint_bandCoord hw,
      show planeBandCoord w = ((planeBandCoord z).1 + m, (planeBandCoord z).2) from
        Prod.ext h₁ h₂.symm,
      planeBandPoint_add_int]

end IsAnnularBand

end Canon
