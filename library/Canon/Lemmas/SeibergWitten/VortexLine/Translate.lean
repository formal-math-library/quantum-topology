/-
The first correction of a vortex along a closed orbit under translations.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Translations
import Canon.Lemmas.SeibergWitten.VortexLine.Basic

/-!
# The correction of a vortex under translations

The linear flow of the plane moves a vortex, so a vortex along a line with this flow needs a
correction.  The covariant derivative of the equation for the correction, along a direction of the
plane, is the equation for its change when the vortex is translated.

## Main result

* `SeibergWitten.PlaneVortex.IsVortex.adjointLinearised_translate`: the equation for the change.
-/

open Complex StableMappingClass.Moduli SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

/-- The function `f` is differentiable at `z` with the Wirtinger derivatives `a` and `b`. -/
private structure HasWirtinger (f : ℂ → ℂ) (a b z : ℂ) : Prop where
  differentiableAt : DifferentiableAt ℝ f z
  eq : wirtinger f z = a ∧ wirtingerBar f z = b

namespace HasWirtinger

variable {f g : ℂ → ℂ} {a b a' b' c z : ℂ}

private theorem add (h : HasWirtinger f a b z) (h' : HasWirtinger g a' b' z) :
    HasWirtinger (fun w => f w + g w) (a + a') (b + b') z := by
  obtain ⟨h, rfl, rfl⟩ := h
  obtain ⟨h', rfl, rfl⟩ := h'
  exact ⟨h.fun_add h', wirtinger_add h h'⟩

private theorem mul (h : HasWirtinger f a b z) (h' : HasWirtinger g a' b' z) :
    HasWirtinger (fun w => f w * g w) (a * g z + f z * a') (b * g z + f z * b') z := by
  obtain ⟨h, rfl, rfl⟩ := h
  obtain ⟨h', rfl, rfl⟩ := h'
  exact ⟨h.fun_mul h', wirtinger_mul h h'⟩

private theorem const_mul (h : HasWirtinger f a b z) (c : ℂ) :
    HasWirtinger (fun w => c * f w) (c * a) (c * b) z := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact ⟨h.const_mul c, wirtinger_const_mul c h⟩

private theorem star (h : HasWirtinger f a b z) :
    HasWirtinger (fun w => conj (f w)) (conj b) (conj a) z := by
  obtain ⟨h, rfl, rfl⟩ := h
  exact ⟨conjCLE.differentiableAt.comp z h, wirtinger_conj h⟩

end HasWirtinger

variable {κ : ℝ} {q α : ℂ → ℂ}

private theorem hasWirtinger_flow (ν : ℝ) (μ z : ℂ) : HasWirtinger (flow ν μ) (I * ν) μ z := by
  have h : HasFDerivAt (flow ν μ) ((I * ν) • ContinuousLinearMap.id ℝ ℂ +
      μ • (conjCLE : ℂ →L[ℝ] ℂ)) z :=
    ((hasFDerivAt_id z).const_mul _).add ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.const_mul _)
  refine ⟨h.differentiableAt, eq_wirtinger_of_fderiv_apply fun v => ?_⟩
  rw [h.fderiv]
  simp

private theorem contDiff_component {η : ℂ → EuclideanSpace ℂ (Fin 2)} (hη : ContDiff ℝ ∞ η)
    (i : Fin 2) : ContDiff ℝ ∞ fun z => η z i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hη

/-- **The correction under translations.**  Let `η` be the correction for the linear flow of the
plane.  Its derivative along `ζ`, with a term for the turning of the frame, is the correction for
the change of the equation when the vortex is translated along `ζ`. -/
theorem _root_.SeibergWitten.PlaneVortex.IsVortex.adjointLinearised_translate
    {η : ℂ → EuclideanSpace ℂ (Fin 2)} {ν : ℝ} {μ : ℂ} (h : IsVortex κ q α) (hκ : 0 < κ)
    (hη : ContDiff ℝ ∞ η)
    (hP : ∀ z, adjointLinearised κ q α η z + I • flow ν μ z • translationMode κ q α z = 0)
    (ζ z : ℂ) : adjointLinearised κ q α (fun z => !₂[fderiv ℝ (fun w => η w 0) z ζ +
        (flow ν μ z * conj ζ).im * translationMode κ q α z 0, along q (fun w => η w 1) ζ z]) z +
      bracketFirst κ (ζ • translationMode κ q α z) (η z) +
      I • (transport q ν μ (fun w => ζ • translationMode κ q α w) z +
        flow ν μ ζ • translationMode κ q α z) = 0 := by
  have hη0 := contDiff_component hη 0
  have hη1 := contDiff_component hη 1
  have hq := h.contDiff_connection
  have hα := h.contDiff_section
  set s : ℂ := ((√(2 * κ) : ℝ) : ℂ)
  set M₀ : ℂ → ℂ := fun w => translationMode κ q α w 0
  set M₁ : ℂ → ℂ := fun w => translationMode κ q α w 1
  have d {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
      HasWirtinger f (wirtinger f z) (wirtingerBar f z) z :=
    ⟨hf.differentiable (by simp) z, rfl, rfl⟩
  have eM₀ : M₀ = fun w => I * √(κ / 2) * (1 - α w * conj (α w)) := funext fun w => by
    rw [mul_conj']
    rfl
  have hM₀ : ContDiff ℝ ∞ M₀ := eM₀ ▸ contDiff_const.mul (contDiff_const.sub
    (hα.mul (conjCLE.contDiff.comp hα)))
  have hM₁ : ContDiff ℝ ∞ M₁ := (contDiff_del hq hα).1.div_const 2
  have hconj : conj (M₀ z) = -M₀ z := by
    rw [eM₀]
    simp only [map_mul, map_sub, conj_I, conj_ofReal, map_one, conj_conj]
    ring
  have h3 : wirtinger (fun _ => 0) z = 0 ∧ wirtingerBar (fun _ => 0) z = 0 := by
    simp [wirtinger, wirtingerBar]
  have h11 : flow ν μ ζ = I * ν * ζ + μ * conj ζ := rfl
  refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have h1 (w : ℂ) : -2 * wirtingerBar (fun w => η w 0) w + (I * s * (conj (α w) * η w 1) +
        I * (flow ν μ w * M₀ w)) = 0 := by
      have h2 : -(2 * wirtingerBar (fun w => η w 0) w) + I * s * conj (α w) * η w 1 +
        I * (flow ν μ w * M₀ w) = 0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) (hP w)
      linear_combination h2
    have h2 := ((d (contDiff_wirtinger hη0).2).const_mul (-2)).add
      ((((d hα).star.mul (d hη1)).const_mul (I * s)).add
        (((hasWirtinger_flow ν μ z).mul (d hM₀)).const_mul I))
    rw [funext h1] at h2
    have h4 := h2.eq.1.symm.trans h3.1
    have h5 := h2.eq.2.symm.trans h3.2
    have h6 := (((d (contDiff_wirtinger hη0).1).const_mul ζ).add
      ((d (contDiff_wirtinger hη0).2).const_mul (conj ζ))).add
        (((((hasWirtinger_flow ν μ z).const_mul (conj ζ)).add
          ((hasWirtinger_flow ν μ z).star.const_mul (-ζ))).mul (d hM₀)).const_mul (-I / 2))
    have h7 : (fun w => fderiv ℝ (fun w => η w 0) w ζ + (flow ν μ w * conj ζ).im * M₀ w) =
        fun w => (ζ * wirtinger (fun w => η w 0) w + conj ζ * wirtingerBar (fun w => η w 0) w) +
          -I / 2 * ((conj ζ * flow ν μ w + -ζ * conj (flow ν μ w)) * M₀ w) := funext fun w => by
      have h8 := sub_conj (flow ν μ w * conj ζ)
      rw [map_mul, conj_conj] at h8
      push_cast at h8
      rw [fderiv_apply_eq]
      linear_combination I / 2 * M₀ w * h8 + (flow ν μ w * conj ζ).im * M₀ w * I_sq
    show -(2 * wirtingerBar (fun w => fderiv ℝ (fun w => η w 0) w ζ +
        (flow ν μ w * conj ζ).im * M₀ w) z) + I * s * conj (α z) * along q (fun w => η w 1) ζ z +
      s * (I * conj (ζ * M₁ z) * η z 1) +
      I * (fderiv ℝ (fun w => ζ * M₀ w) z (flow ν μ z) - I * ν * (ζ * M₀ z) + μ * conj (ζ * M₀ z) +
        flow ν μ ζ * M₀ z) = 0
    have h9 := congrArg conj (h.dbar_eq_zero z)
    simp only [dbar, map_sub, map_mul, conj_I, Complex.conj_ofNat, map_zero] at h9
    have h10 : M₁ z = del q α z / 2 := rfl
    rw [LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm (contDiff_infty.1 hη0 2)] at h4
    rw [h7, h6.eq.2, fderiv_apply_eq, ((d hM₀).const_mul ζ).eq.1, ((d hM₀).const_mul ζ).eq.2, along,
      h10, del, del, dbar, h11]
    simp only [map_mul, map_sub, map_div₀, conj_I, conj_ofReal, Complex.conj_ofNat, conj_conj]
    linear_combination ζ * h4 + conj ζ * h5 + I * μ * conj ζ * hconj - I * s * ζ * η z 1 / 2 * h9
  · set D := del q fun w => η w 1
    set B := dbar q fun w => η w 1
    obtain ⟨cD, cB⟩ : ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ B := contDiff_del hq hη1
    have h1 (w : ℂ) : -1 * D w + (-(I * s) * (α w * η w 0) + I * (flow ν μ w * M₁ w)) = 0 := by
      have h2 : -D w - I * s * α w * η w 0 + I * (flow ν μ w * M₁ w) = 0 :=
        congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) (hP w)
      linear_combination h2
    have h2 := ((d cD).const_mul (-1)).add ((((d hα).mul (d hη0)).const_mul (-(I * s))).add
        (((hasWirtinger_flow ν μ z).mul (d hM₁)).const_mul I))
    rw [funext h1] at h2
    have h4 := h2.eq.1.symm.trans h3.1
    have h5 := h2.eq.2.symm.trans h3.2
    have h6 := (((d cD).const_mul ζ).add ((d cB).const_mul (conj ζ))).const_mul (1 / 2)
    have h7 : (fun w => along q (fun w => η w 1) ζ w) =
        fun w => 1 / 2 * (ζ * D w + conj ζ * B w) := funext fun w => by
      rw [along]
      ring
    have h8 := sub_conj (flow ν μ z * conj ζ)
    rw [map_mul, conj_conj] at h8
    push_cast at h8
    have h9 : dbar q D z = del q B z - 4 * (wirtinger q z).im * η z 1 := dbar_del hq hη1
    have h10 := h.dbar_eq_zero z
    have h14 : dbar q M₁ z - I * s * α z * M₀ z = 0 :=
      congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) (h.linearised_translationMode hκ.le z)
    have h12 : M₁ z = del q α z / 2 := rfl
    have h13 : s * M₀ z = 2 * I * (wirtinger q z).im := by
      have h15 : √(2 * κ) * √(κ / 2) = κ := by
        rw [← Real.sqrt_mul (by positivity), show 2 * κ * (κ / 2) = κ ^ 2 by ring,
          Real.sqrt_sq hκ.le]
      have h16 := congrArg ofReal h15
      have h17 := congrArg ofReal (h.curvature_eq z)
      push_cast at h16 h17
      have h18 : M₀ z = I * √(κ / 2) * (1 - ‖α z‖ ^ 2) := rfl
      rw [h18]
      linear_combination I * (1 - ‖α z‖ ^ 2) * h16 - I * h17
    show -del q (fun w => along q (fun w => η w 1) ζ w) z - I * s * α z *
        (fderiv ℝ (fun w => η w 0) z ζ + (flow ν μ z * conj ζ).im * M₀ z) +
      s * (I * conj (ζ * M₀ z) * η z 1 - I * η z 0 * (ζ * M₁ z)) +
      I * (along q (fun w => ζ * M₁ w) (flow ν μ z) z + flow ν μ ζ * M₁ z) = 0
    rw [h7, del, h6.eq.1, fderiv_apply_eq, along, del, dbar, ((d hM₁).const_mul ζ).eq.1,
      ((d hM₁).const_mul ζ).eq.2, h11, map_mul, hconj]
    rw [del] at h9 h12
    rw [dbar] at h9 h10 h14
    linear_combination ζ * h4 + conj ζ * h5 + conj ζ / 2 * h9 -
      I / 2 * (conj ζ * q z + ζ * conj (q z)) * h1 z - I * conj ζ * η z 1 * h13 +
      I * s * η z 0 * conj ζ / 2 * h10 +
      (ζ * conj (flow ν μ z) - flow ν μ z * conj ζ) * I / 2 * h14 +
      s * α z * M₀ z / 2 * h8 - I * s * η z 0 * ζ * h12 +
      (s * α z * M₀ z * (ζ * conj (flow ν μ z) - conj ζ * flow ν μ z) / 2 -
        2 * conj ζ * η z 1 * (wirtinger q z).im) * I_sq

end SeibergWitten.VortexLine
