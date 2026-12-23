/-
Integration by parts with cut-off functions on the plane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts with cut-off functions

A cut-off function has compact support in an open set, and the other functions are only defined
there. Besides the plain rules this contains a formula for the integral of `z (f + ∂̄ l)` for a
one-form `f dz̄ + g dz` and a function `l` that is only defined where the cut-off function is not
constant: it contains only the exterior derivative of the one-form, and the sum of the one-form and
`dl`.

## Main results

* `SeibergWitten.ZeroLine.integral_mul_fderiv_add`: integration by parts.
* `SeibergWitten.ZeroLine.integral_moment`: the first moment of a one-form.
-/

open Complex MeasureTheory Set StableMappingClass.Moduli Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

section Parts

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {U : Set E} {ψ g : E → ℂ}

/-- The product of a continuous function with compact support and a function that is continuous near
the support. -/
theorem integrable_mul_of_tsupport_subset [IsFiniteMeasureOnCompacts μ] (hU : IsOpen U)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (hg : ContinuousOn g U) :
    Integrable (fun p => ψ p * g p) μ :=
  (continuous_of_tsupport fun _ hz => hψ.continuousAt.mul (hg.continuousAt (hU.mem_nhds
    (hs (tsupport_mul_subset_left hz))))).integrable_of_hasCompactSupport hc.mul_right

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **Integration by parts** with a function that is only defined near the support. -/
theorem integral_mul_fderiv_add (hU : IsOpen U) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) (hg : ContDiffOn ℝ 1 g U) (a b : ℂ) (x y : E) :
    Integrable (fun p => ψ p * (a * fderiv ℝ g p x + b * fderiv ℝ g p y) +
        (a * fderiv ℝ ψ p x + b * fderiv ℝ ψ p y) * g p) μ ∧
      ∫ p, (ψ p * (a * fderiv ℝ g p x + b * fderiv ℝ g p y) +
        (a * fderiv ℝ ψ p x + b * fderiv ℝ ψ p y) * g p) ∂μ = 0 := by
  have key (x : E) : Integrable (fun p => ψ p * fderiv ℝ g p x + fderiv ℝ ψ p x * g p) μ ∧
      ∫ p, (ψ p * fderiv ℝ g p x + fderiv ℝ ψ p x * g p) ∂μ = 0 := by
    have h₁ : Integrable (fun p => ψ p * fderiv ℝ g p x) μ := integrable_mul_of_tsupport_subset hU
      hψ.continuous hc hs
      ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
    have h₂ : Integrable (fun p => fderiv ℝ ψ p x * g p) μ := integrable_mul_of_tsupport_subset hU
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.fderiv_apply ℝ x)
      ((tsupport_fderiv_apply_subset ℝ x).trans hs) hg.continuousOn
    refine ⟨h₁.add h₂, ?_⟩
    rw [integral_add h₁ h₂, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₂ h₁
      (integrable_mul_of_tsupport_subset hU hψ.continuous hc hs hg.continuousOn)
      (fun z _ => hψ.differentiable one_ne_zero z) fun z hz =>
        (hg.contDiffAt (hU.mem_nhds (hs hz))).differentiableAt one_ne_zero, neg_add_cancel]
  have e (p : E) : ψ p * (a * fderiv ℝ g p x + b * fderiv ℝ g p y) +
      (a * fderiv ℝ ψ p x + b * fderiv ℝ ψ p y) * g p =
        a * (ψ p * fderiv ℝ g p x + fderiv ℝ ψ p x * g p) +
          b * (ψ p * fderiv ℝ g p y + fderiv ℝ ψ p y * g p) := by
    ring
  simp only [e]
  refine ⟨((key x).1.const_mul a).add ((key y).1.const_mul b), ?_⟩
  rw [integral_add ((key x).1.const_mul a) ((key y).1.const_mul b), integral_const_mul,
    integral_const_mul, (key x).2, (key y).2, mul_zero, mul_zero, add_zero]

end Parts

variable {ρ f g l : ℂ → ℂ} {U V : Set ℂ}

/-- **Integration by parts** for the Wirtinger derivatives. -/
theorem integral_mul_wirtinger_add (hU : IsOpen U) (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    (hs : tsupport ρ ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (Integrable (fun z => ρ z * wirtinger f z + wirtinger ρ z * f z) ∧
      ∫ z, (ρ z * wirtinger f z + wirtinger ρ z * f z) = 0) ∧
    Integrable (fun z => ρ z * wirtingerBar f z + wirtingerBar ρ z * f z) ∧
      ∫ z, (ρ z * wirtingerBar f z + wirtingerBar ρ z * f z) = 0 := by
  have h1 (f : ℂ → ℂ) (z : ℂ) : wirtinger f z =
      2⁻¹ * fderiv ℝ f z 1 + -(I / 2) * fderiv ℝ f z I := by
    rw [wirtinger]
    ring
  have h2 (f : ℂ → ℂ) (z : ℂ) : wirtingerBar f z =
      2⁻¹ * fderiv ℝ f z 1 + I / 2 * fderiv ℝ f z I := by
    rw [wirtingerBar]
    ring
  simp only [h1, h2]
  exact ⟨integral_mul_fderiv_add hU hρ hc hs hf _ _ 1 I,
    integral_mul_fderiv_add hU hρ hc hs hf _ _ 1 I⟩

/-- The Wirtinger derivatives vanish where the derivative does. -/
theorem tsupport_wirtinger_subset (ρ : ℂ → ℂ) : tsupport (wirtinger ρ) ⊆ tsupport (fderiv ℝ ρ) ∧
    tsupport (wirtingerBar ρ) ⊆ tsupport (fderiv ℝ ρ) := by
  constructor <;> refine closure_mono fun z hz h0 => hz ?_
  · simp [wirtinger, h0]
  · simp [wirtingerBar, h0]

/-- The mixed derivatives agree. -/
theorem wirtinger_wirtingerBar_of_contDiffAt {u : ℂ → ℂ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    wirtinger (wirtingerBar u) z = wirtingerBar (wirtinger u) z := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (v : ℂ) : HasFDerivAt (fun w => fderiv ℝ u w v) ((fderiv ℝ (fderiv ℝ u) z).flip v) z := by
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have h1 : fderiv ℝ (wirtinger u) z = _ :=
    (((h 1).sub ((h I).const_mul I)).mul_const (2⁻¹ : ℂ)).fderiv
  have h2 : fderiv ℝ (wirtingerBar u) z = _ :=
    (((h 1).add ((h I).const_mul I)).mul_const (2⁻¹ : ℂ)).fderiv
  rw [wirtinger, wirtingerBar, h1, h2]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [(hu.isSymmSndFDerivAt (by simp)).eq I 1]
  ring

/-- **The first moment** of the one-form `f dz̄ + g dz`, cut off, and of a function `l` that is
defined where the cut-off function `ρ` is not constant. -/
theorem integral_moment (hU : IsOpen U) (hV : IsOpen V) (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hρU : tsupport ρ ⊆ U) (hρV : tsupport (fderiv ℝ ρ) ⊆ V)
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) (hl : ContDiffOn ℝ 1 l V) :
    Integrable (fun z => z * (ρ z * f z - wirtingerBar ρ z * l z)) ∧
      ∫ z, z * (ρ z * f z - wirtingerBar ρ z * l z) =
        -∫ z, z ^ 2 / 2 * (ρ z * (wirtinger f z - wirtingerBar g z) +
          (wirtinger ρ z * (f z + wirtingerBar l z) -
            wirtingerBar ρ z * (g z + wirtinger l z))) := by
  have hw := contDiff_wirtinger hρ
  have hwc := hasCompactSupport_wirtinger hc
  have hz : ContDiff ℝ ∞ fun z : ℂ => z ^ 2 / 2 := (contDiff_id.pow 2).div_const 2
  have dz (z : ℂ) : wirtinger (fun z : ℂ => z ^ 2 / 2) z = z ∧
      wirtingerBar (fun z : ℂ => z ^ 2 / 2) z = 0 := by
    have h := wirtinger_of_differentiableAt (f := fun z : ℂ => z ^ 2 / 2) (z := z) (by fun_prop)
    refine ⟨h.1.trans ?_, h.2⟩
    simp
  have hd {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (z : ℂ) :=
    wirtinger_mul (hz.differentiable (by simp) z) (hφ.differentiable (by simp) z)
  have hs (φ : ℂ → ℂ) : tsupport (fun z => z ^ 2 / 2 * φ z) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have t1 := (integral_mul_wirtinger_add hU ((hz.mul hρ).of_le (by simp)) hc.mul_left
    ((hs ρ).trans hρU) hf).1
  have t2 := (integral_mul_wirtinger_add hU ((hz.mul hρ).of_le (by simp)) hc.mul_left
    ((hs ρ).trans hρU) hg).2
  have t3 := (integral_mul_wirtinger_add hV ((hz.mul hw.2).of_le (by simp)) hwc.2.mul_left
    ((hs _).trans ((tsupport_wirtinger_subset ρ).2.trans hρV)) hl).1
  have t4 := (integral_mul_wirtinger_add hV ((hz.mul hw.1).of_le (by simp)) hwc.1.mul_left
    ((hs _).trans ((tsupport_wirtinger_subset ρ).1.trans hρV)) hl).2
  simp only [(hd hρ _).1, (hd hρ _).2, (hd hw.1 _).2, (hd hw.2 _).1, (dz _).1, (dz _).2]
    at t1 t2 t3 t4
  have i1 : Integrable fun z => z * (ρ z * f z - wirtingerBar ρ z * l z) := by
    have j1 : Integrable fun z => z * ρ z * f z := integrable_mul_of_tsupport_subset hU
      (continuous_id.mul hρ.continuous) hc.mul_left (tsupport_mul_subset_right.trans hρU)
      hf.continuousOn
    have j2 : Integrable fun z => z * wirtingerBar ρ z * l z :=
      integrable_mul_of_tsupport_subset hV (continuous_id.mul hw.2.continuous) hwc.2.mul_left
        (tsupport_mul_subset_right.trans ((tsupport_wirtinger_subset ρ).2.trans hρV))
        hl.continuousOn
    refine (j1.sub j2).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  have i2 := ((t1.1.sub t2.1).sub t3.1).add t4.1
  have i3 := (integral_add' ((t1.1.sub t2.1).sub t3.1) t4.1).trans (congrArg₂ _
    ((integral_sub' (t1.1.sub t2.1) t3.1).trans (congrArg₂ _ (integral_sub' t1.1 t2.1) rfl)) rfl)
  rw [t1.2, t2.2, t3.2, t4.2, sub_zero, sub_zero, add_zero] at i3
  refine ⟨i1, ?_⟩
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm, ← i3, ← eq_sub_iff_add_eq, ← integral_sub i2 i1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, Pi.add_apply,
    wirtinger_wirtingerBar_of_contDiffAt ((contDiff_infty.1 hρ 2).contDiffAt (x := z))]
  ring

end SeibergWitten.ZeroLine
