/-
The energy of trajectories for perturbations near a moving exact one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearPaths
import Canon.Lemmas.SeibergWitten.LargeField.AntiSelfDual
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearLineEnergy

/-!
# The energy near moving exact one-forms

Let a perturbation of the monopole equations be near an exact one-form that moves for a bounded
time. The energy of a line is bounded by the fall of the values and the flux of its curvature
through the velocity of the one-forms. How near the perturbations must be depends on a bound for the
one-forms alone, not on the time for which they move.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_integral_sq_le_velocityFlux`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The energy of lines for perturbations near moving exact one-forms**: the fall of the values
and the flux of the curvature through the velocity bound it. -/
theorem exists_forall_integral_sq_le_velocityFlux (D : SliceDatum) (M : ℝ) (N : ℕ) : ∃ ρ > 0,
    ∀ {ξ : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}, IsSmoothFunctionFamily ξ →
      (∀ t ≤ -S, ξ t = ξ (-S)) → (∀ t ≥ S, ξ t = ξ S) →
      (∀ t, fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (ξ t), 0) ≤ M) →
      ∀ (h : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ (-S))))
        (h' : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ S))) {p},
      D.IsNearPath (fun t => exactForm D.isLocalFrameOn (ξ t)) ρ N p → ∀ {z x y},
        IsFlowOn D.isLocalFrameOn D.field p univ z → TendsToField D.frame atBot z x →
        TendsToField D.frame atTop z y → ∀ a b, a ≤ b →
          ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤
            5 * ((D.perturb h).value x 0 - (D.perturb h').value y 0 +
              (D.velocityFlux ξ z - D.velocityFlux ξ 0) / 4) + 1 := by
  have he := D.isLocalFrameOn
  obtain ⟨ρ, hρ, hE⟩ := D.exists_forall_integral_sq_le_fall M N
  refine ⟨ρ, hρ, fun {ξ S} hξ hl hr hM h h' {p} hp {z x y} hz hx hy a b hab => ?_⟩
  have hws : IsSmoothFamily fun t => ((exactForm he (ξ t), 0) : MonopoleFloer.Field D.Slice) :=
    ⟨SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl hξ, contMDiff_const⟩
  have ht (t : ℝ) : IsTame he D.field fun _ => (exactForm he (ξ t), 0) :=
    isTame_exactPerturbation (hξ.comp (contMDiff_const.prodMk contMDiff_id))
  have hα0 (t : ℝ) (ht : |S| + 1 ≤ |t|) : (fun y => deriv (fun t => ξ t y) t) = 0 := by
    have h1 {ξ₀} (h : ξ =ᶠ[𝓝 t] fun _ => ξ₀) : (fun y => deriv (fun t => ξ t y) t) = 0 :=
      funext fun y => (h.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
    rcases le_abs.1 ht with ht | ht
    · exact h1 ((eventually_gt_nhds (show S < t by linarith [le_abs_self S])).mono
        fun s hs => hr s hs.le)
    · exact h1 ((eventually_lt_nhds (show t < -S by linarith [le_abs_self S])).mono
        fun s hs => hl s hs.le)
  have hzs := isSmoothField_slice hz.1
  have h0 : IsSmoothFamily fun _ : ℝ => (0 : MonopoleFloer.Field D.Slice) :=
    ⟨contMDiff_const, contMDiff_const⟩
  -- the functional at the ends
  have hfun {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {x}
      (hx : TendsToField D.frame l z x) {q} (hq : IsTame he D.field q) :=
    (D.perturb hq).tendsto_functional hzs (hx.isSmoothField he hzs)
      ((tendsToField_iff he hzs (hx.isSmoothField he hzs)).1 hx)
  have h1 {t t' : ℝ} (h' : ξ t = ξ t') (hq : IsTame he D.field (exactPerturbation he (ξ t'))) :
      (D.perturb (ht t)).functional = (D.perturb hq).functional := by
    have h1 {c : D.Slice → Fin 3 → ℝ} (hc : IsTame he D.field (exactPerturbation he c))
        (h2 : ξ t = c) : (D.perturb (ht t)).functional = (D.perturb hc).functional := by
      subst h2
      rfl
    exact h1 _ h'
  have h2 := (((hfun hx h).comp tendsto_neg_atTop_atBot).sub_const ((D.perturb h).functional 0)
    |>.sub ((hfun hy h').sub_const ((D.perturb h').functional 0)) |>.add_const
      ((D.velocityFlux ξ z - D.velocityFlux ξ 0) / 4)).const_mul 5 |>.add_const 1
  simp only [value, Int.cast_zero, mul_zero, add_zero]
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b, eventually_ge_atTop (|S| + 1)]
    with T ha hb hT
  have hS := le_abs_self S
  have hS' := neg_abs_le S
  have h3 := fall_sub_fall hws ht hz.1 h0 hξ.deriv (fun t y k =>
    (SeibergWitten.LargeField.deriv_frameCurl hξ k t y).trans (congrArg
      (fun f => frameCurl he f k y) (funext₂ fun i y =>
        (hasDerivAt_pi.1 (hξ.differentiableAt y t).hasDerivAt i).deriv))) (-T) T
  rw [intervalIntegral_sub_starCurvature hξ.deriv hα0 hz.1 h0 hT, h1 (hl _ (by linarith)) h,
    h1 (hr _ (by linarith)) h'] at h3
  have h4 : D.fall (fun t => exactForm he (ξ t)) (fun _ => 0) (-T) T = 0 := by
    have h8 (t : ℝ) : timeDeriv 1 (fun _ => (0 : MonopoleFloer.Field D.Slice)) t = 0 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const t _) (funext fun y => deriv_const t _)
    simp [fall, h8, fieldInner]
  have h5 := (intervalIntegral.integral_mono_interval (by linarith) hab hb
    (ae_of_all _ fun _ => sq_nonneg _) ((MonopoleFloer.continuous_fieldNorm_sq he
      (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1) 0).intervalIntegrable _ _)).trans
        (hE hws ht hM p hp.fieldNorm_sub_le hp.exists_eq z hz (-T) T (by linarith))
  refine h5.trans ?_
  rw [h4] at h3
  simp only [velocityFlux, Function.comp_apply]
  change D.fall _ z (-T) T - 0 = _ + 1 / 4 * (_ - curvatureFlux he D.field _ 0) at h3
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
