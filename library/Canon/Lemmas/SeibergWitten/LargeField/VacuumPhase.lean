/-
The phase of the vacua of a unit field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Stress
import Canon.Lemmas.SeibergWitten.LargeField.WindingSlice

/-!
# The phase of a vacuum

The spinor of a vacuum of a unit field has no zeros, and the Dirac equation gives the derivative of
its phase in terms of the field.  So the curvature of the vacua is a second derivative of the field,
up to a fixed two-form.

## Main results

* `SeibergWitten.LargeField.IsVacuumAt.eventually_phaseForm_eq`
* `SeibergWitten.LargeField.IsVacuumAt.starCurvature_eq_sub_frameCurl`
-/

open EmbeddedContact Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {x : MonopoleFloer.Field Y} {y : Y}

include hdir hn hv1

/-- **The phase of a vacuum** of a unit field, as a constant path. -/
theorem IsVacuumAt.eventually_phaseForm_eq (hx : IsVacuumAt he u v x y) (t : ℝ) :
    ∀ᶠ z in 𝓝 y, ‖alphaPath he u v (fun _ => x) t z‖ = 1 ∧
      ∀ k, 2 * phaseForm he u v (fun _ => x) t z k = -frameCurl he (fun i y => v y i) k z := by
  have h1 : ∀ᶠ z in 𝓝 y, IsVacuumAt he u v x z := by
    filter_upwards [hx.spinorVector_eq.eventually_nhds, hx.dirac_eq_zero.eventually_nhds]
      with z h1 h2 using ⟨hx.isSmoothField, h1, h2⟩
  have h2 : ∀ᶠ z in 𝓝 y, alphaPath he u v (fun _ => x) t z = x.2 z := by
    filter_upwards [h1] with z hz
    have h3 := hz.imQ_mul_eq hn fun h => by simpa [h] using hv1 z
    rw [hv1, Real.sqrt_one, inv_one, one_smul] at h3
    rw [alphaPath, alphaPart, h3, mul_assoc, imQ_mul_self_of_dotProduct_self (hn z), mul_neg_one,
      sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  filter_upwards [h1, h2.eventually_nhds] with z hz h3
  have h4 : ‖alphaPath he u v (fun _ => x) t z‖ = 1 := by
    have h5 := norm_imQ_spinorVector (hn z) (x.2 z)
    rw [hz.spinorVector_eq.self_of_nhds, norm_imQ (hv1 z)] at h5
    rw [h3.self_of_nhds]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h5.symm
  refine ⟨h4, fun k => ?_⟩
  have h5 : cutInverse 1 = 1 := by
    rw [← one_mul (cutInverse 1), mul_cutInverse, Real.smoothTransition.one_of_one_le (by norm_num)]
  have h6 : IsPathAt he u v (starCurvature he u x.1) 0 (fun _ => x) t z :=
  { smooth := ⟨isSmoothFunctionFamily_const hx.isSmoothField.1,
      isSmoothFunctionFamily_const hx.isSmoothField.2⟩
    deriv_form := .of_forall fun p k => by simp
    deriv_spinor := by
      filter_upwards [continuous_snd.continuousAt.eventually hz.dirac_eq_zero] with p hp
      rw [deriv_const, hp] }
  have h7 := (spinorVector_system hdir hn h6).2 k
  rw [deriv_const, frameCurl_congr he (μ' := fun i y => v y i) fun l =>
    hz.spinorVector_eq.mono fun y hy => congrFun hy l] at h7
  have h8 : ∀ᶠ p : ℝ × Y in 𝓝 (t, z), alphaPath he u v (fun _ => x) p.1 p.2 = x.2 p.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually h3] with p hp using hp
  rw [h7, phaseForm, h4, one_pow, h5, phaseDeriv, phaseDeriv,
    covariantPath_congr (g := fun _ => x.2) h8, h3.self_of_nhds]
  ring

/-- **The curvature of the vacua** of a unit field, where `B` is the two-form in the formula for the
zeros of spinors. -/
theorem IsVacuumAt.starCurvature_eq_sub_frameCurl [CompactSpace Y] [T2Space Y]
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hx : IsVacuumAt he u v x y) {B : Y → Fin 3 → ℝ}
    (hB : ∀ z, IsSmoothFamily z → ∀ τ, IsWindingForm he u v z τ → ∀ t y k,
      4 * Real.pi * τ (t, y) ![(0, e (k + 1) y), (0, e (k + 2) y)] =
        B y k - starCurvature he u (z t).1 y k +
          2 * frameCurl he (fun k y => phaseForm he u v z t y k) k y) (k : Fin 3) :
    starCurvature he u x.1 y k =
      B y k - frameCurl he (fun i y => frameCurl he (fun i y => v y i) i y) k y := by
  have hz : IsSmoothFamily fun _ : ℝ => x := ⟨isSmoothFunctionFamily_const hx.isSmoothField.1,
    isSmoothFunctionFamily_const hx.isSmoothField.2⟩
  obtain ⟨τ, hτ⟩ := exists_isWindingForm hdir hn hv hz
  have h1 := hx.eventually_phaseForm_eq hdir hn hv1 0
  have h2 : τ (0, y) = 0 := hτ.eq_zero hdir hn hv hv1 hz fun h => by
    have h3 : ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 < 3 / 4 := h
    rw [h1.self_of_nhds.1] at h3
    norm_num at h3
  have h3 := hB _ hz τ hτ 0 y k
  have h4 := frameCurl_add_mul (he := he) (FrameHodge.contMDiff_frameCurl_pi he hv)
    ((isSmoothFunctionFamily_phaseForm (he := he) (u := u) hdir hv hz).contMDiff 0) 2 k y
  rw [frameCurl_congr he (μ' := fun _ _ => 0) fun l => h1.mono fun z hz => by
    rw [hz.2, add_neg_cancel]] at h4
  have h5 : frameCurl he (fun _ _ => 0) k y = 0 := by
    simp [frameCurl, FrameHodge.frameDeriv_constant]
  rw [h2, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, mul_zero] at h3
  linarith

end SeibergWitten.LargeField
