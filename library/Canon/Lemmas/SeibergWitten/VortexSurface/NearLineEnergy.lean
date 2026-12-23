/-
The energy of lines for perturbations near a moving one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidEnergy

/-!
# The energy of lines near a moving one-form

Let a perturbation of the monopole equations be near a moving one-form.  The energy of a line is
bounded by that of a given line for the moving one-form itself, the change of the functional and the
flux of the curvature.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.intervalIntegral_sub_starCurvature`: the fluxes.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_forall_integral_sq_le`: the energy.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {α : ℝ → D.Slice → Fin 3 → ℝ} (hα : IsSmoothFunctionFamily α)
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
include hα

/-- The difference of two fluxes. -/
theorem intervalIntegral_sub_starCurvature (hαS : ∀ t, S ≤ |t| → α t = 0)
    {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) (hz : IsSmoothFamily z) {T : ℝ}
    (hT : S ≤ T) :
    ∫ t in -T..T, ∫ y, α t y ⬝ᵥ (starCurvature D.isLocalFrameOn D.field (v t).1 y -
        starCurvature D.isLocalFrameOn D.field (z t).1 y) ∂frameVolume D.frame =
      curvatureFlux D.isLocalFrameOn D.field α v - curvatureFlux D.isLocalFrameOn D.field α z := by
  have he := D.isLocalFrameOn
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have h1 {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) :
      IsSmoothFunctionFamily fun t y => α t y ⬝ᵥ starCurvature he D.field (v t).1 y := by
    have h1 : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => x.1 ⬝ᵥ x.2 := by
      simp only [dotProduct]
      fun_prop
    exact h1.contMDiff.comp (hα.prodMk_space (contMDiff_pi_space.2 fun k =>
      contMDiff_starCurvature_family he hdir hv k))
  have h2 {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) :
      Continuous fun t => ∫ y, α t y ⬝ᵥ starCurvature he D.field (v t).1 y ∂frameVolume D.frame :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_integral he (h1 hv) t).continuousAt
  have h3 {v : ℝ → MonopoleFloer.Field D.Slice} : curvatureFlux he D.field α v =
      ∫ t in -T..T, ∫ y, α t y ⬝ᵥ starCurvature he D.field (v t).1 y ∂frameVolume D.frame := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_).symm
    have h4 : |t| < T := (lt_of_not_ge fun h4 => ht (by simp [hαS t h4])).trans_le hT
    exact ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2.le⟩
  rw [h3, h3, ← intervalIntegral.integral_sub ((h2 hv).intervalIntegrable _ _)
    ((h2 hz).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h4 {v : ℝ → MonopoleFloer.Field D.Slice} (hv : IsSmoothFamily v) :=
    integrable_frameVolume he ((h1 hv).continuous.comp (Continuous.prodMk_right t))
  simp only [dotProduct_sub]
  exact integral_sub (h4 hv) (h4 hz)

/-- **The energy of lines for near perturbations** of a moving one-form: that of a given exact line,
the change of the functional and the flux of the curvature bound it. -/
theorem IsRigidLine.exists_forall_integral_sq_le (h : D.IsRigidLine w S b η x y z)
    (hαS : ∀ t, S ≤ |t| → α t = 0) (hw : ∀ t y k,
      deriv (fun s => w s y k) t = frameCurl D.isLocalFrameOn (fun i y => α t y i) k y) {K : ℝ}
    (hK : ∀ a b, a ≤ b →
      ∫ t in a..b, fieldInner D.frame (timeDeriv 1 z t) (timeDeriv 1 z t) ≤ K) (N : ℕ) :
    ∃ ρ > 0, ∀ {p : ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice},
      (∀ t x, IsSmoothField x → fieldNorm D.frame 0 (p t x - (w t, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)) →
      (∃ s : Fin N → ℝ, ∀ a b, a ≤ b → (∀ i, s i + 1 < a ∨ b < s i) →
        ∃ r, IsTame D.isLocalFrameOn D.field r ∧ ∀ t ∈ Icc a b, p t = r ∧ w t = w a) →
      ∀ {v x' y'}, IsFlowOn D.isLocalFrameOn D.field p univ v → TendsToField D.frame atBot v x' →
        TendsToField D.frame atTop v y' → ∀ a b, a ≤ b →
          ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤
            5 * (K + (h.drop x' y' - h.drop x y) +
              (curvatureFlux D.isLocalFrameOn D.field α v -
                curvatureFlux D.isLocalFrameOn D.field α z) / 4) + 1 := by
  have he := D.isLocalFrameOn
  have hws : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field D.Slice) :=
    ⟨h.contMDiff_form, contMDiff_const⟩
  have hz := h.isMovingLine.smooth
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, fieldNorm D.frame 0 ((w t, 0) : MonopoleFloer.Field D.Slice) ≤ M := by
    have h1 : Continuous fun t => fieldNorm D.frame 0 ((w t, 0) : MonopoleFloer.Field D.Slice) :=
      (MonopoleFloer.continuous_fieldNorm_sq he hws 0).sqrt.congr fun t =>
        Real.sqrt_sq (Real.sqrt_nonneg _)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|S|) (b := |S|)).bddAbove_image h1.continuousOn
    have h2 {t : ℝ} (ht : t ∈ Icc (-|S|) |S|) := hM (mem_image_of_mem _ ht)
    refine ⟨M, fun t => ?_⟩
    obtain ht | ht := le_or_gt t (-S)
    · rw [h.eq_left ht]
      exact h2 ⟨neg_le_neg (le_abs_self S), neg_le_abs S⟩
    obtain ht' | ht' := le_or_gt S t
    · rw [h.eq_right ht']
      exact h2 ⟨neg_abs_le S, le_abs_self S⟩
    · exact h2 ⟨by linarith [le_abs_self S], by linarith [le_abs_self S]⟩
  obtain ⟨ρ, hρ, hE⟩ := D.exists_forall_integral_sq_le_fall M N
  refine ⟨ρ, hρ, fun {p} hp hs {v x' y'} hv hx' hy' a b hab => ?_⟩
  have hvs := isSmoothField_slice hv.1
  -- the functional at the ends
  have hdrop {v : ℝ → MonopoleFloer.Field D.Slice} {x' y'} (hv : IsSmoothFamily v)
      (hx' : TendsToField D.frame atBot v x') (hy' : TendsToField D.frame atTop v y') :
      Tendsto (fun T => h.drop (v (-T)) (v T)) atTop (𝓝 (h.drop x' y')) := by
    have h1 := isSmoothField_slice hv
    have h2 {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {x'}
        (hx' : TendsToField D.frame l v x') {q}
        (hq : IsTame D.isLocalFrameOn D.field q) :=
      (D.perturb hq).tendsto_functional h1 (hx'.isSmoothField he h1)
        ((tendsToField_iff he h1 (hx'.isSmoothField he h1)).1 hx')
    exact ((h2 hx' (h.isTame (-S))).comp tendsto_neg_atTop_atBot).sub (h2 hy' (h.isTame S))
  refine ge_of_tendsto (((((hdrop hv.1 hx' hy').sub (hdrop hz h.isMovingLine.tendsto_atBot
    h.tendsto_atTop)).const_add K).add_const _).const_mul 5 |>.add_const 1) ?_
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b, eventually_ge_atTop S]
    with T ha hb hT
  have h1 := h.fall_sub_fall hv.1 hα hw hT
  rw [intervalIntegral_sub_starCurvature hα hαS hv.1 hz hT, fall_of_isFlowOn
    ⟨hz, fun t _ => h.isMovingLine.flow t⟩] at h1
  have h2 := hK (-T) T (by linarith)
  have h3 := (intervalIntegral.integral_mono_interval (by linarith) hab hb
    (ae_of_all _ fun _ => sq_nonneg _) ((MonopoleFloer.continuous_fieldNorm_sq he
      (MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1) 0).intervalIntegrable _ _)).trans
        (hE hws h.isTame hM p hp hs v hv (-T) T (by linarith))
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
