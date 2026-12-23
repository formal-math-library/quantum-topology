import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.HoleInterior
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The disc around `∞` of the Riemann sphere and its coordinate `1 / z`

The complement `outerDisc` of the open unit disc around `0` in the Riemann sphere `OnePoint ℂ` is
the closed disc `|z| ≥ 1` around `∞`.  The coordinate `1 / z` maps it bijectively onto the closed
unit disc of the plane, its interior onto the open unit disc, and is holomorphic; the point
`z = ζ⁻¹` of its boundary circle has the coordinate `ζ`.  Complex conjugation of the sphere
preserves the disc.
-/

open Set Topology OnePoint Complex
open scoped Manifold ContDiff ComplexConjugate
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSphereDisc

/-- The closed disc `|z| ≥ 1` of the Riemann sphere, around `∞`: the complement of the open
coordinate disc `|z| < 1`. -/
def outerDisc : Set (OnePoint ℂ) := {x | x ∉ chartZero.symm '' Metric.ball (0 : ℂ) 1}

/-- The point `∞` lies in the disc around `∞`. -/
theorem infty_mem_outerDisc : (∞ : OnePoint ℂ) ∈ outerDisc := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

/-- A point `z` of the plane lies in the disc around `∞` exactly when `1 ≤ ‖z‖`. -/
theorem coe_mem_outerDisc_iff (z : ℂ) : (z : OnePoint ℂ) ∈ outerDisc ↔ 1 ≤ ‖z‖ := by
  constructor
  · intro h
    by_contra hlt
    exact h ⟨z, by simpa using lt_of_not_ge hlt, rfl⟩
  · rintro h ⟨w, hw, hwz⟩
    rw [chartZero_symm_apply, OnePoint.coe_eq_coe] at hwz
    rw [hwz, Metric.mem_ball, dist_zero_right] at hw
    exact absurd h (not_le.2 hw)

/-- The coordinate `1 / z` of `∞` is `0`. -/
theorem chartInfty_infty : chartInfty (∞ : OnePoint ℂ) = 0 := by
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe]

/-- The coordinate `1 / z` of a point `z ≠ 0` of the plane is `z⁻¹`. -/
theorem chartInfty_coe {z : ℂ} (hz : z ≠ 0) : chartInfty (z : OnePoint ℂ) = z⁻¹ := by
  rw [chartInfty_apply, sphereInv_coe_of_ne hz, chartZero_coe]

/-- The coordinate `1 / z` is defined on the disc around `∞`. -/
theorem outerDisc_subset_source : outerDisc ⊆ chartInfty.source := by
  intro x hx
  rw [chartInfty_source]
  induction x using OnePoint.rec with
  | infty => exact ⟨0, rfl⟩
  | coe z =>
    have hz : z ≠ 0 := by
      rintro rfl
      have := (coe_mem_outerDisc_iff 0).1 hx
      simp at this
      linarith
    exact ⟨z⁻¹, (sphereInv_coe_of_ne hz).symm⟩

/-- The coordinate `1 / z` maps the disc around `∞` bijectively onto the closed unit disc. -/
theorem bijOn_chartInfty_outerDisc : BijOn chartInfty outerDisc (Metric.closedBall 0 1) := by
  refine ⟨?_, chartInfty.injOn.mono outerDisc_subset_source, ?_⟩
  · intro x hx
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_infty]
    | coe z =>
      have h1 : 1 ≤ ‖z‖ := (coe_mem_outerDisc_iff z).1 hx
      have hz : z ≠ 0 := by
        rintro rfl
        simp at h1
        linarith
      rw [chartInfty_coe hz, mem_closedBall_zero_iff, norm_inv]
      exact inv_le_one_of_one_le₀ h1
  · intro w hw
    by_cases hw0 : w = 0
    · exact ⟨(∞ : OnePoint ℂ), infty_mem_outerDisc, by rw [hw0, chartInfty_infty]⟩
    · refine ⟨((w⁻¹ : ℂ) : OnePoint ℂ), (coe_mem_outerDisc_iff _).2 ?_, by
        rw [chartInfty_coe (inv_ne_zero hw0), inv_inv]⟩
      rw [norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.2 hw0)).2 (by simpa using hw)

/-- The coordinate `1 / z` is continuous on the disc around `∞`. -/
theorem continuousOn_chartInfty_outerDisc : ContinuousOn chartInfty outerDisc :=
  chartInfty.continuousOn.mono outerDisc_subset_source

/-- The interior of the disc around `∞` is the complement of the closed coordinate disc
`|z| ≤ 1`. -/
theorem interior_outerDisc :
    interior outerDisc = {x | x ∉ chartZero.symm '' Metric.closedBall (0 : ℂ) 1} := by
  have h := RiemannSurfaceHoles.interior_compl_image_ball (fun _ : Unit => chartZero)
    (fun _ => by simp [chartZero_target])
  have h1 : {x : OnePoint ℂ | ∀ _ : Unit, x ∉ chartZero.symm '' Metric.ball (0 : ℂ) 1} =
      outerDisc := by
    ext x
    exact ⟨fun hx => hx (), fun hx _ => hx⟩
  have h2 : {x : OnePoint ℂ | ∀ _ : Unit, x ∉ chartZero.symm '' Metric.closedBall (0 : ℂ) 1} =
      {x | x ∉ chartZero.symm '' Metric.closedBall (0 : ℂ) 1} := by
    ext x
    exact ⟨fun hx => hx (), fun hx _ => hx⟩
  rw [← h1, ← h2]
  exact h

/-- A point `z` of the plane lies in the interior of the disc around `∞` exactly when
`1 < ‖z‖`. -/
theorem coe_mem_interior_outerDisc_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ interior outerDisc ↔ 1 < ‖z‖ := by
  rw [interior_outerDisc]
  constructor
  · intro h
    by_contra hle
    exact h ⟨z, by simpa using le_of_not_gt hle, rfl⟩
  · rintro h ⟨w, hw, hwz⟩
    rw [chartZero_symm_apply, OnePoint.coe_eq_coe] at hwz
    rw [hwz, mem_closedBall_zero_iff] at hw
    exact absurd h (not_lt.2 hw)

/-- The coordinate `1 / z` maps the interior of the disc around `∞` bijectively onto the open
unit disc. -/
theorem bijOn_chartInfty_interior_outerDisc :
    BijOn chartInfty (interior outerDisc) (Metric.ball 0 1) := by
  refine ⟨?_, chartInfty.injOn.mono (interior_subset.trans outerDisc_subset_source), ?_⟩
  · intro x hx
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_infty]
    | coe z =>
      have h1 : 1 < ‖z‖ := (coe_mem_interior_outerDisc_iff z).1 hx
      have hz : z ≠ 0 := by
        rintro rfl
        simp at h1
        linarith
      rw [chartInfty_coe hz, mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ h1
  · intro w hw
    by_cases hw0 : w = 0
    · refine ⟨(∞ : OnePoint ℂ), ?_, by rw [hw0, chartInfty_infty]⟩
      rw [interior_outerDisc]
      rintro ⟨v, -, hv⟩
      exact OnePoint.coe_ne_infty v hv
    · refine ⟨((w⁻¹ : ℂ) : OnePoint ℂ), (coe_mem_interior_outerDisc_iff _).2 ?_, by
        rw [chartInfty_coe (inv_ne_zero hw0), inv_inv]⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hw0)).2 (by simpa using hw)

/-- The coordinate `1 / z` is holomorphic on the interior of the disc around `∞`. -/
theorem mdifferentiableOn_chartInfty_interior_outerDisc :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartInfty (interior outerDisc) :=
  (mdifferentiableOn_atlas (I := 𝓘(ℂ)) (Or.inr rfl : chartInfty ∈ atlas ℂ (OnePoint ℂ))).mono
    (interior_subset.trans outerDisc_subset_source)

/-- The point `z = ζ⁻¹` of the unit circle has the coordinate `1 / z = ζ`. -/
theorem chartInfty_symm_inv_circle (ζ : Circle) : chartInfty (chartZero.symm (ζ : ℂ)⁻¹) = ζ := by
  rw [chartZero_symm_apply, chartInfty_coe (inv_ne_zero ζ.coe_ne_zero), inv_inv]

/-- Complex conjugation of the Riemann sphere. -/
def sphereConj : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Homeomorph.onePointCongr Complex.conjCLE.toHomeomorph

/-- Conjugation of the sphere conjugates the points of the plane. -/
@[simp] theorem sphereConj_coe (z : ℂ) :
    sphereConj (z : OnePoint ℂ) = ((conj z : ℂ) : OnePoint ℂ) :=
  rfl

/-- Conjugation of the sphere fixes `∞`. -/
@[simp] theorem sphereConj_infty : sphereConj (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := rfl

/-- Conjugation of the sphere is an involution. -/
theorem sphereConj_sphereConj (x : OnePoint ℂ) : sphereConj (sphereConj x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp

/-- Conjugation of the sphere maps the disc around `∞` into itself. -/
theorem sphereConj_mem_outerDisc {x : OnePoint ℂ} (hx : x ∈ outerDisc) :
    sphereConj x ∈ outerDisc := by
  induction x using OnePoint.rec with
  | infty => exact infty_mem_outerDisc
  | coe z =>
    rw [sphereConj_coe, coe_mem_outerDisc_iff, RCLike.norm_conj]
    exact (coe_mem_outerDisc_iff z).1 hx

/-- Conjugation of the sphere maps the disc around `∞` bijectively onto itself. -/
theorem bijOn_sphereConj_outerDisc : BijOn sphereConj outerDisc outerDisc :=
  ⟨fun _ hx => sphereConj_mem_outerDisc hx, sphereConj.injective.injOn, fun y hy =>
    ⟨sphereConj y, sphereConj_mem_outerDisc hy, sphereConj_sphereConj y⟩⟩

/-- Conjugation of the sphere maps the boundary point `z = ζ⁻¹` to the boundary point `z = ζ`. -/
theorem sphereConj_symm_inv_circle (ζ : Circle) :
    sphereConj (chartZero.symm (ζ : ℂ)⁻¹) = chartZero.symm ((ζ⁻¹ : Circle) : ℂ)⁻¹ := by
  rw [chartZero_symm_apply, chartZero_symm_apply, sphereConj_coe, Circle.coe_inv_eq_conj, map_inv₀]

end RiemannSphereDisc
