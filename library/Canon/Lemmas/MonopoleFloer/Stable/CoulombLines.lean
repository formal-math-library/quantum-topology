/-
Flow lines in Coulomb gauge on the blow-up, for all tame perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Limits.CoulombGauge
import Canon.Lemmas.MonopoleFloer.Limits.GaugeEnds
import Canon.Lemmas.MonopoleFloer.Limits.LineSteps
import Canon.Lemmas.MonopoleFloer.Limits.Trajectories
import Canon.Lemmas.MonopoleFloer.Opposite.Tame
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Stable.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Exponentials
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.OrientedFrame
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Flow lines in Coulomb gauge

A flow line between monopoles, for any tame perturbation, lies below a line on the blow-up in
Coulomb gauge, after a gauge transformation which is constant in time.  Its constants depend only on
the energy, on the growth of the perturbation and on the rate.  The flow between the ends is the
same.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isRatedLine`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)}

/-- **Flow lines in Coulomb gauge.** -/
theorem exists_isRatedLine (A B : ℝ) : ∃ M, ∀ {p} (hp : IsTame D.isLocalFrameOn D.field p),
    IsLinearlyBounded D.frame B p →
    ∀ {a a' : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field p}
      {x x' : MonopoleFloer.Field D.Slice} {y : ℝ → MonopoleFloer.Field D.Slice},
      IsMonopole D.isLocalFrameOn D.field p x → IsMonopole D.isLocalFrameOn D.field p x' →
      a.IsRepresentedBy D.isLocalFrameOn D.field p (blowUp D.frame x) →
      a'.IsRepresentedBy D.isLocalFrameOn D.field p (blowUp D.frame x') →
      IsFlowLine D.isLocalFrameOn D.field p x x' y →
      (∀ s t, (D.perturb hp).functional (y s) - (D.perturb hp).functional (y t) ≤ A) → ∀ {L : ℝ},
      (∀ t, |rate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (y t))| ≤ L) →
      ∃ g ∈ gaugeGroup D.Slice, ∃ (θ : ℝ → D.Slice → ℝ)
        (v w : ℝ → FrameFields D.orientedFrame.isFrame SpinorPair) (c c' : BlownUp D.Slice)
        (z z' : FrameFields D.orientedFrame.isFrame SpinorPair),
        IsCoulombPath D.field (fun t => (blowUp D.frame (y t)).gauge D.isLocalFrameOn D.field g)
          θ v ∧
        IsRatedLine D.field D.perturbation M L p v w ∧
        (∀ t, (extendedSection.symm ⇑(w t)).2 = gaugeField D.isLocalFrameOn D.field
          (fun y => Complex.exp (θ t y * Complex.I))
            (gaugeField D.isLocalFrameOn D.field g (y t))) ∧
        a.IsRepresentedBy D.isLocalFrameOn D.field p c ∧
        a'.IsRepresentedBy D.isLocalFrameOn D.field p c' ∧ ⇑z = extendedSection (0, c.toPair) ∧
        ⇑z' = extendedSection (0, c'.toPair) ∧ ‖z‖ ≤ M ∧
        (D.perturb hp).flow c.blowDown c'.blowDown = (D.perturb hp).flow x x' ∧
        ∀ k, Tendsto (fun t => hT.embed k (v t)) atBot (𝓝 (hT.embed k z)) ∧
          Tendsto (fun t => hT.embed k (v t)) atTop (𝓝 (hT.embed k z')) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hj := isJetScale_freeOperator (e := D.orientedFrame) hu hu0 hn hT
  obtain ⟨M, hM⟩ := exists_isCoulombPath (e := D.orientedFrame) hu hu0 (hT := hT) (4 * A) B
  refine ⟨M, fun {p} hp hB {a a' x x' y} hx hx' ha ha' hy hA {L} hL => ?_⟩
  have hys := isSmoothField_slice hy.smooth
  have hy0 := hy.spinor_ne_zero hu hu0 hp hx.spinor_ne_zero
  have hyb (t : ℝ) : (blowUp D.frame (y t)).blowDown = y t :=
    blowDown_blowUp D.isLocalFrameOn (hys t) (hy0 t)
  have hγ := isTrajectory_blowUp hu hu0 hp hy hx hx' ha ha'
  have hA0 : 0 ≤ 4 * A := mul_nonneg (by norm_num) ((sub_nonneg.2 le_rfl).trans (hA 0 0))
  have hE (s t : ℝ) : ∫ τ in s..t, fieldNorm D.frame 0
      (gradient D.isLocalFrameOn D.field p (blowUp D.frame (y τ)).blowDown) ^ 2 ≤ 4 * A := by
    have h1 (s t : ℝ) (hst : s ≤ t) : ∫ τ in s..t, fieldNorm D.frame 0
        (gradient D.isLocalFrameOn D.field p (blowUp D.frame (y τ)).blowDown) ^ 2 ≤ 4 * A := by
      refine (intervalIntegral.integral_congr fun τ _ => ?_).trans_le
        ((integral_fieldNorm_sq_le (D := D.perturb hp) hst ⟨hy.smooth, fun t _ => hy.flow t⟩).trans
          (mul_le_mul_of_nonneg_left (hA s t) (by norm_num)))
      simp only [hyb, hy.flow, fieldNorm_neg]
    rcases le_total s t with hst | hst
    · exact h1 s t hst
    · rw [intervalIntegral.integral_symm]
      exact (neg_nonpos.2 (intervalIntegral.integral_nonneg hst fun _ _ => sq_nonneg _)).trans hA0
  by_contra hG
  obtain ⟨g, hg, θ, v, w, c, c', z, z', hv, hvw, hw, hc, hc', hz, hz', hzM, hl⟩ :=
    hM p hp hB a a' _ hγ hE
  have hγg := hγ.gauge hu hu0 hp hg
  have hr : IsRatedLine D.field D.perturbation M L p v w := ⟨hvw, hw, fun t => by
    rw [hv.pairPoint_eq (e := D.orientedFrame) hn hu0 hγg.2.1,
      rate_gauge hu hu0 D.isTame (hv.mem_gaugeGroup t) (hγg.2.1 t).1,
      rate_gauge hu hu0 D.isTame hg (hγ.2.1 t).1]
    exact hL t⟩
  refine hG ⟨g, hg, θ, v, w, c, c', z, z', hv, hr, fun t => ?_, hc, hc', hz, hz', hzM, ?_, hl⟩
  · have h1 := hv.pairPoint_eq (e := D.orientedFrame) hn hu0 hγg.2.1 t
    rw [hvw.coe_eq, LinearEquiv.symm_apply_apply]
    refine (congrArg BlownUp.blowDown h1).trans ?_
    rw [blowDown_gauge, blowDown_gauge, hyb]
  · have hC : ∃ C, ∀ t, ‖v t‖ ≤ C := by
      obtain ⟨a, ha⟩ := eventually_atBot.1 ((hl 0).1.norm.eventually_le_const (lt_add_one _))
      obtain ⟨b, hb⟩ := eventually_atTop.1 ((hl 0).2.norm.eventually_le_const (lt_add_one _))
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        (hj.continuous_embed hr.isSmoothFamily 0).continuousOn
      refine ⟨max C (max (‖hT.embed 0 z‖ + 1) (‖hT.embed 0 z'‖ + 1)), fun t =>
        (Completion.norm_coe (v t)).symm.trans_le ?_⟩
      rcases le_total t a with h1 | h1
      · exact (ha t h1).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rcases le_total b t with h2 | h2
        · exact (hb t h2).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact (hC t ⟨h1, h2⟩).trans (le_max_left _ _)
    have hθ := hr.isCoulombGauge hu hu0 hγg hv hC
    have key {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] (hl : l = atBot ∨ l = atTop)
        {x : MonopoleFloer.Field D.Slice} (hx : IsMonopole D.isLocalFrameOn D.field p x)
        (h1 : TendsToField D.frame l y x) {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c)
        {z : FrameFields D.orientedFrame.isFrame SpinorPair}
        (hz : ⇑z = extendedSection (0, c.toPair))
        (h2 : Tendsto (fun t => hT.embed 0 (v t)) l (𝓝 (hT.embed 0 z))) :
        ∃ f : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ c.blowDown = gaugeField D.isLocalFrameOn
          D.field (fun y => Complex.exp (f y * Complex.I))
            (gaugeField D.isLocalFrameOn D.field g x) := by
      have h3 := tendsToPoint_blowUp D.isLocalFrameOn hys hx.smooth hx.spinor_ne_zero h1
      have h4 := isConfiguration_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero
      obtain ⟨f, hf, h5⟩ := hθ.exists_pairPoint_eq (e := D.orientedFrame) hj hu0 hv hγg.2.1 hl
        (h4.1.gauge hn hg hu0) (h3.gauge hn hg (fun t => (hγ.2.1 t).1) h4.1.1) h2
      rw [hz, LinearEquiv.symm_apply_apply, pairPoint_toPair hc] at h5
      exact ⟨f, hf, by rw [h5, blowDown_gauge, blowDown_gauge,
        blowDown_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero]⟩
    obtain ⟨f, hf, h1⟩ := key (.inl rfl) hx hy.tendsto_atBot hc.1.1 hz (hl 0).1
    obtain ⟨f', hf', h1'⟩ := key (.inr rfl) hx' hy.tendsto_atTop hc'.1.1 hz' (hl 0).2
    have hgs := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg hx.smooth
    have hgs' := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg hx'.smooth
    rw [h1, h1']
    exact (flow_gaugeField_exp_gaugeField_exp (D := D.perturb hp) hgs hf hgs' hf').trans
      (flow_gaugeField_gaugeField (D := D.perturb hp) hg hx.smooth hx'.smooth)

end FurtherProofs.MonopoleKnot.SliceDatum
