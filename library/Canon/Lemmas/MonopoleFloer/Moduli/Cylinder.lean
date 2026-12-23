/-
Configurations on the cylinder, blown up without a norm, and their restrictions to the slices.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath

/-!
# Configurations on the cylinder

On the cylinder `ℝ × Y` the space of configurations is blown up without a norm: a point is a
connection, the ray of the multiples of a spinor that is not zero, and a spinor on this ray.  It is
recorded by the connection, the first spinor and the factor.  Two records give the same class if a
gauge transformation of the cylinder and a change of the spinor on the ray carry one to the other.
In a slice the spinor has a norm, so a point restricts to a point of the blow-up over `Y`.

## Main definitions

* `MonopoleFloer.CylinderField Y`: the configurations.
* `MonopoleFloer.CylinderField.IsEquivalent he u P P'`: they give the same class.
* `MonopoleFloer.CylinderField.slice e P t`: the restriction to a slice.
* `MonopoleFloer.IsCylinderMonopole he u q P`: the perturbed monopole equations.

## Main results

* `MonopoleFloer.CylinderField.equivalence_isEquivalent`
* `MonopoleFloer.CylinderField.slice_gauge`: the restrictions of equivalent configurations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (direction_sq_add_sq_add_sq norm_spinorSMul spinorSMul_smul)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A configuration on the cylinder `ℝ × Y`, blown up without a norm: a connection, a spinor which
spans a ray, and the factor by which it is multiplied to give the spinor of the configuration. -/
@[ext]
structure CylinderField (Y : Type*) where
  /-- The component of the connection in the direction of the time. -/
  time : ℝ → Y → ℝ
  /-- The connection and the spinor which spans the ray, in the slices. -/
  fields : ℝ → Field Y
  /-- The factor. -/
  scale : ℝ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

namespace CylinderField

/-- The configuration moved by the gauge transformation `g` of the cylinder, with the spinor on the
ray multiplied by `r`. -/
def gauge (g : ℝ → Y → ℂ) (r : ℝ) (P : CylinderField Y) : CylinderField Y where
  time t y := P.time t y - 2 * ((g t y)⁻¹ * deriv (fun s => g s y) t).im
  fields t := ((gaugeField he u (g t) (P.fields t)).1, r • (gaugeField he u (g t) (P.fields t)).2)
  scale := r⁻¹ * P.scale

/-- Two configurations on the cylinder differ by a gauge transformation and by the choice of the
spinor on the ray. -/
def IsEquivalent (P P' : CylinderField Y) : Prop :=
  ∃ (g : ℝ → Y → ℂ) (r : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × Y => g p.1 p.2) ∧
    (∀ t y, ‖g t y‖ = 1) ∧ 0 < r ∧ P' = P.gauge he u g r

variable (e) in
/-- The restriction of the configuration to the slice at the time `t`. -/
def slice [MeasurableSpace Y] [BorelSpace Y] (P : CylinderField Y) (t : ℝ) : BlownUp Y :=
  ⟨(P.fields t).1, P.scale * (blowUp e (P.fields t)).radius, (blowUp e (P.fields t)).spinor⟩

end CylinderField

/-- The gradient of the perturbed functional at the connection `a` with the spinor `s φ`, where the
spinor part is divided by `s`.  For `s = 0` it is the derivative along `φ` instead. -/
def rayGradient (q : Field Y → Field Y) (s : ℝ) (x : Field Y) : Field Y :=
  ((gradient he u q (x.1, s • x.2)).1, spinorGradient he u q ⟨x.1, s, x.2⟩)

/-- The configuration on the cylinder solves the perturbed monopole equations: its velocity for the
connection is minus the gradient of the perturbed functional. -/
structure IsCylinderMonopole (q : Field Y → Field Y) (P : CylinderField Y) : Prop where
  contMDiff_time : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => P.time p.1 p.2
  isSmoothFamily : IsSmoothFamily P.fields
  scale_nonneg : 0 ≤ P.scale
  exists_ne_zero : ∃ t, (P.fields t).2 ≠ 0
  gaugeVelocity_eq (t : ℝ) :
    gaugeVelocity he u P.time P.fields t = -rayGradient he u q P.scale (P.fields t)

namespace CylinderField

variable {he u}

/-- The trivial transformation. -/
theorem gauge_one (P : CylinderField Y) : P.gauge he u (fun _ _ => 1) 1 = P := by
  simp [gauge, gaugeField_one]

/-- Gauge transformations commute with multiples of the spinor. -/
theorem gaugeField_smul (g : Y → ℂ) (r : ℝ) (x : Field Y) : gaugeField he u g (x.1, r • x.2) =
    ((gaugeField he u g x).1, r • (gaugeField he u g x).2) :=
  Prod.ext rfl (funext fun _ => spinorSMul_smul _ _ _ _)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A smooth function on the cylinder is differentiable in the time. -/
theorem differentiableAt_time {g : ℝ → Y → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2) (t : ℝ) (y : Y) :
    DifferentiableAt ℝ (fun s => g s y) t :=
  (hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) t

section

variable (hu0 : ∀ y, u y ≠ 0) {g h : ℝ → Y → ℂ}
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => g p.1 p.2)
  (hg1 : ∀ t y, ‖g t y‖ = 1)
  (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => h p.1 p.2)
  (hh1 : ∀ t y, ‖h t y‖ = 1)

omit [IsManifold (𝓡 3) ∞ Y] in
include hg hg1 in
/-- The transformations of the slices. -/
theorem mem_gaugeGroup_slice (t : ℝ) : g t ∈ gaugeGroup Y :=
  ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), hg1 t⟩

include hu0 hg hg1 hh hh1 in
/-- Products of transformations. -/
theorem gauge_gauge (r s : ℝ) (P : CylinderField Y) :
    (P.gauge he u h s).gauge he u g r = P.gauge he u (fun t y => h t y * g t y) (r * s) := by
  refine CylinderField.ext (funext fun t => funext fun y => ?_) (funext fun t => ?_) ?_
  · have h0 : h t y ≠ 0 := norm_ne_zero_iff.1 (by simp [hh1])
    have g0 : g t y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1])
    have h1 : (h t y * g t y)⁻¹ * deriv (fun s => h s y * g s y) t =
        (h t y)⁻¹ * deriv (fun s => h s y) t + (g t y)⁻¹ * deriv (fun s => g s y) t := by
      rw [deriv_fun_mul (differentiableAt_time hh t y) (differentiableAt_time hg t y)]
      field_simp
    simp only [gauge, h1, Complex.add_im]
    ring
  · have h1 := gaugeField_gaugeField (he := he) hu0 (mem_gaugeGroup_slice hg hg1 t)
      (mem_gaugeGroup_slice hh hh1 t) (P.fields t)
    simp only [gauge, gaugeField_smul, ← h1, smul_smul]
  · simp only [gauge, mul_inv, mul_assoc]

end

/-- **Equivalence of configurations** on the cylinder. -/
theorem equivalence_isEquivalent (hu0 : ∀ y, u y ≠ 0) :
    Equivalence (IsEquivalent (e := e) he u) where
  refl P := ⟨fun _ _ => 1, 1, contMDiff_const, fun _ _ => norm_one, one_pos, P.gauge_one.symm⟩
  symm := by
    rintro P _ ⟨g, r, hg, hg1, hr, rfl⟩
    have hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => (g p.1 p.2)⁻¹ :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp hg).congr fun p =>
        Complex.inv_eq_conj (hg1 _ _)
    refine ⟨fun t y => (g t y)⁻¹, r⁻¹, hg', fun t y => by simp [hg1], inv_pos.2 hr, ?_⟩
    rw [gauge_gauge hu0 hg' (fun t y => by simp [hg1]) hg hg1, inv_mul_cancel₀ hr.ne']
    have h1 (t y) : g t y * (g t y)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hg1]))
    simp only [h1, gauge_one]
  trans := by
    rintro P _ _ ⟨h, s, hh, hh1, hs, rfl⟩ ⟨g, r, hg, hg1, hr, rfl⟩
    exact ⟨_, r * s, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) hh hg, fun t y => by
      simp [hg1, hh1], mul_pos hr hs, gauge_gauge hu0 hg hg1 hh hh1 r s P⟩

/-- **The restrictions to the slices** of a configuration and of its transform. -/
theorem slice_gauge [MeasurableSpace Y] [BorelSpace Y] (hu0 : ∀ y, u y ≠ 0) {g : ℝ → Y → ℂ}
    (hg1 : ∀ t y, ‖g t y‖ = 1) {r : ℝ} (hr : 0 < r) (P : CylinderField Y) (t : ℝ) :
    (P.gauge he u g r).slice e t = (P.slice e t).gauge he u (g t) := by
  have h1 : (blowUp e ((P.gauge he u g r).fields t)).radius =
      r * (blowUp e (P.fields t)).radius := by
    have h2 (y : Y) : ‖(r • (gaugeField he u (g t) (P.fields t)).2) y‖ ^ 2 =
        r ^ 2 * ‖(P.fields t).2 y‖ ^ 2 := by
      rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, gaugeField,
        norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg1 t y)]
    simp only [blowUp, gauge, BlownUp.radius_mk, h2, integral_const_mul]
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  refine BlownUp.ext rfl ?_ (funext fun y => ?_)
  · show r⁻¹ * P.scale * (blowUp e ((P.gauge he u g r).fields t)).radius = P.scale * _
    rw [h1, mul_comm r⁻¹, mul_assoc, inv_mul_cancel_left₀ hr.ne']
  · show (blowUp e ((P.gauge he u g r).fields t)).radius⁻¹ •
      (r • (gaugeField he u (g t) (P.fields t)).2) y =
        SeibergWitten.spinorSMul _ _ ((blowUp e (P.fields t)).radius⁻¹ • (P.fields t).2 y)
    rw [h1, spinorSMul_smul, Pi.smul_apply, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
    rfl

end CylinderField

end MonopoleFloer
