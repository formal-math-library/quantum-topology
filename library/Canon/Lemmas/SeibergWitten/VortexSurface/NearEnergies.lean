/-
The energies of near connections.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# Energies of near connections

For the data of a contact form the energy of a connection is an affine function of its components.
It does not change under gauge transformations, near connections have nearly the same energy, and
that of the reducible stationary pairs is large for large perturbations.

## Main results

* `SeibergWitten.VortexSurface.IsReebPath.reebEnergy_eq`: a formula for the energy.
* `SeibergWitten.VortexSurface.IsReebPath.reebEnergy_gaugeField`: gauge transforms.
* `SeibergWitten.VortexSurface.IsReebPath.exists_abs_reebEnergy_sub_le`: near connections.
* `SeibergWitten.VortexSurface.IsReebPath.eventually_lt_reebEnergy`: reducible stationary pairs.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.IsReebPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {c : ℝ} {x : MonopoleFloer.Field Y}

/-- The energy is an affine function of the components of the connection. -/
theorem reebEnergy_eq [MeasurableSpace Y] [BorelSpace Y] (hP : IsReebPath P o α v)
    (hx : IsSmoothField x) : reebEnergy P α c x =
      c - (4 * Real.pi)⁻¹ * ∫ y, x.1 y ⬝ᵥ v y ∂frameVolume (P.frame 0) := by
  borelize Y
  have h := hP.isReebFrame
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
  have h1 := integral_dotProduct_starCurvature_sub
    (u := fun y => ∑ k, P.direction y k • P.frame 0 k y) (contMDiff_pi_space.2 h.contMDiff_apply)
    (fun y k => h.frameCurl_eq k y) h0 hx.1
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, neg_dotProduct, integral_neg] at h1
  rw [reebEnergy, VortexLine.energy, h1]
  ring

variable [ConnectedSpace Y]

/-- The energies of gauge transforms. -/
theorem reebEnergy_gaugeField (hP : IsReebPath P o α v) (hx : IsSmoothField x) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (r : ℝ) : reebEnergy P α c
      (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g x :) = reebEnergy P α c x := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.exists_eq
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  have hu0 := (P.datum r).field_ne_zero
  have h := LargeField.starCurvature_gaugeField (he := he) (contMDiff_direction he (P.datum r).field
    (P.datum r).contMDiff_field hu0) (fun y => dotProduct_direction_self he _ (hu0 y)) hg hx
  borelize Y
  exact congrArg (fun F : Y → Fin 3 → ℝ => (4 * Real.pi)⁻¹ * (∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
    (starCurvature he (P.datum r).field 0 y - F y) ∂frameVolume e) + c) h

/-- **The energies of near connections.** -/
theorem exists_abs_reebEnergy_sub_le (hP : IsReebPath P o α v) : ∃ C : ℝ, 0 < C ∧
    ∀ x y : MonopoleFloer.Field Y, IsSmoothField x → IsSmoothField y → ∀ δ,
      (∀ p, ‖(x - y).1 p‖ ≤ δ) → |reebEnergy P α c x - reebEnergy P α c y| ≤ C * δ := by
  borelize Y
  have h := hP.isReebFrame
  have he := P.isLocalFrameOn 0
  have := isFiniteMeasure_frameVolume he
  refine ⟨(4 * Real.pi)⁻¹ * (3 * (frameVolume (P.frame 0)).real univ), ?_, fun x y hx hy δ hδ => ?_⟩
  · have := frameVolume_real_univ_pos he
    positivity
  have hi {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      Integrable (fun y => x.1 y ⬝ᵥ v y) (frameVolume (P.frame 0)) :=
    integrable_frameVolume he (hx.1.continuous.dotProduct h.contMDiff.continuous)
  rw [hP.reebEnergy_eq hx, hP.reebEnergy_eq hy, sub_sub_sub_cancel_left, ← mul_sub,
    ← integral_sub (hi hy) (hi hx), abs_mul, abs_of_pos (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_right_comm, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun p => ?_)
  rw [← sub_dotProduct]
  refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (b := ∑ _ : Fin 3, δ) (by simp)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (LargeField.abs_apply_le_one
    (h.dotProduct_self p) k)).trans ((norm_le_pi_norm _ k).trans ?_)
  rw [norm_sub_rev]
  exact hδ p

/-- **The energies of the reducible stationary pairs** tend to infinity. -/
theorem eventually_lt_reebEnergy (hP : IsReebPath P o α v) (L : ℝ) : ∀ᶠ r in atTop,
    ∀ x, IsStationary (P.datum r).isLocalFrameOn (P.datum r).field (P.datum r).perturbation x →
      x.2 = 0 → L < reebEnergy P α c x := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.exists_eq
  borelize Y
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  have h : IsReebFrame o he α v := hP.isReebFrame
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hV := frameVolume_real_univ_pos he
  have := isFiniteMeasure_frameVolume he
  have hF : Continuous (starCurvature he u 0) := continuous_pi fun k =>
    ((LargeField.isSmoothFunctionFamily_starCurvature (he := he) (a := fun _ => 0)
      (contMDiff_direction he u (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero)
        contMDiff_const k).contMDiff 0).continuous
  set I := ∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ starCurvature he u 0 y ∂frameVolume e
  filter_upwards [eventually_gt_atTop ((4 * Real.pi * (L - c) - I) / (frameVolume e).real univ)]
    with r hr
  intro (x : MonopoleFloer.Field Y) hx hx0
  have h1 : starCurvature he u x.1 = fun y => -(r • v y) := funext fun y => funext fun k => by
    have h2 : starCurvature he u x.1 y k - 2 * (quadratic (direction he u y) (x.2 y)
        (Pi.single k 1)).im + r * v y k = 0 :=
      congrFun (congrFun (congrArg Prod.fst hx.gradient_eq_zero) y) k
    have h3 : (quadratic (direction he u y) 0 (Pi.single k 1)).im = 0 := by
      simp [quadratic, spinorInner, clifford, spinorSMul]
    have h4 : x.2 y = 0 := congrFun hx0 y
    rw [h4, h3, mul_zero, sub_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  change L < (4 * Real.pi)⁻¹ * (∫ y, (fun k => α y fun _ => e k y) ⬝ᵥ
    (starCurvature he u 0 y - starCurvature he u x.1 y) ∂frameVolume e) + c
  have h2 (y : Y) : (fun k => α y fun _ => e k y) ⬝ᵥ (starCurvature he u 0 y - -(r • v y)) =
      (fun k => α y fun _ => e k y) ⬝ᵥ starCurvature he u 0 y + r := by
    rw [sub_neg_eq_add, dotProduct_add, dotProduct_smul, h.dotProduct_eq_one, smul_eq_mul, mul_one]
  simp only [h1, h2]
  rw [integral_add (integrable_frameVolume he ((contMDiff_pi_space.2
    h.contMDiff_apply).continuous.dotProduct hF)) (integrable_const r), integral_const, smul_eq_mul]
  rw [div_lt_iff₀ hV] at hr
  rw [← sub_lt_iff_lt_add, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
  linarith

end SeibergWitten.VortexSurface.IsReebPath
