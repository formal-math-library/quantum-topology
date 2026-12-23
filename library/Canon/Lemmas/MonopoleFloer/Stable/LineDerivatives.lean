/-
Bounds for the derivatives of a perturbation along converging flow lines.
-/
import Canon.Lemmas.MonopoleFloer.Push.PairsBelow
import Canon.Lemmas.MonopoleFloer.Push.PathSequences
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives

/-!
# Derivatives along converging lines

If flow lines for changed perturbations tend to a flow line between two monopoles, then a bound for
the derivatives of a tame perturbation along the limit holds along these lines as well, up to a
small error, also if the perturbation changes.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_fieldDerivative_le`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MonopoleFloer Set MeasureTheory
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E}

/-- **Bounds for the derivatives** of a perturbation along a flow line survive along flow lines that
tend to it. -/
theorem eventually_fieldDerivative_le (hε : Tendsto ε atTop (𝓝 0))
    {x y : MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice} (h' : ∀ᶠ n in atTop, ∃ x' y', x'.2 ≠ 0 ∧
      IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation x' y' (z' n))
    (hz' : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n t => blowUp D.frame (z' n t))
      fun t => blowUp D.frame (z t))
    {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hp : IsTame D.isLocalFrameOn D.field p) {c c' : ℝ} (hcc : c < c')
    (hpz : ∀ t h, IsSmoothField h →
      fieldNorm D.frame 0 (fieldDerivative p ![h] (z t)) ≤ c * fieldNorm D.frame 0 h) :
    ∀ᶠ n in atTop, ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (p + Q.map (ε n)) ![h] (z' n t)) ≤ c' * fieldNorm D.frame 0 h := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu hu0
  have hγ := isTrajectory_blowUp hu hu0 D.isTame hz hx hy ⟨hx.isCriticalPoint, rfl⟩
    ⟨hy.isCriticalPoint, rfl⟩
  have hzs := isSmoothField_slice hz.smooth
  have hz0 := hz.spinor_ne_zero hu hu0 D.isTame hx.spinor_ne_zero
  have hs : ∀ᶠ n in atTop, ∀ t, IsSmoothField (z' n t) ∧ (z' n t).2 ≠ 0 :=
    h'.mono fun n ⟨_, _, h0, h⟩ t => ⟨isSmoothField_slice h.smooth t,
      h.spinor_ne_zero hu hu0 (D.change Q (ε n)).isTame h0 t⟩
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', hnear⟩ := hz'
  refine hγ.eventually_forall (hθ'.and hs) fun n t w hn' hgood hw hlim => ?_
  have hγ' (i : ℕ) (t : ℝ) := isConfiguration_blowUp he ((hgood i).2 t).1 ((hgood i).2 t).2
  have hθs (i : ℕ) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (θ' (n i) t) :=
    (hgood i).1.2.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨ψ, α, hψ, h1⟩ := exists_subseq_gauge hu hu0 hγ hg hθ
    (fun m r hr => (hnear m r hr).mono fun n h t => (h t).2) hn'
      (fun i => ⟨fun t => (hγ' i t).1, (hgood i).1.1, hθs i⟩) hw hlim
  set k : ℕ → D.Slice → ℂ := fun i y => g' (n (ψ i)) y * (g y)⁻¹ * Complex.exp
    ((θ' (n (ψ i)) (t (ψ i)) y - θ (t (ψ i)) y - α i) * Complex.I)
  have hk (i : ℕ) : k i ∈ gaugeGroup D.Slice := by
    refine mul_mem_gaugeGroup (mul_mem_gaugeGroup (hgood _).1.1 (inv_mem_gaugeGroup hg)) ?_
    simpa using exp_mem_gaugeGroup (((hθs (ψ i) (t (ψ i))).sub
      (hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))).sub
        (contMDiff_const (c := α i))) 1
  -- the pairs below
  have h2 := h1.tendsto_fieldNorm_blowDown he (fun i => ((hγ' _ _).1.gauge hn (hk i) hu0).1) hw.1 2
  have h3 := (hlim.comp hψ.tendsto_atTop).tendsto_fieldNorm_blowDown he
    (fun i => (isConfiguration_blowUp he (hzs _) (hz0 _)).1.1) hw.1 2
  simp only [blowDown_gauge, blowDown_blowUp he ((hgood _).2 _).1 ((hgood _).2 _).2,
    blowDown_blowUp he (hzs _) (hz0 _)] at h2 h3
  have hw' : IsSmoothField w.blowDown := ⟨hw.1.1, (isSmoothField_smul hw.1 w.radius).2⟩
  have hx' (i : ℕ) := isSmoothField_gaugeField (he := he) hn (hk i)
    ((hgood (ψ i)).2 (t (ψ i))).1
  obtain ⟨r, hr, h4⟩ := exists_forall_fieldNorm_fieldDerivative_sub_le hp hw'
    (half_pos (sub_pos.2 hcc))
  obtain ⟨i, h5, h6⟩ := ((Q.eventually_fieldNorm_fieldDerivative_sub_le hx' hw' h2
    (hε.comp (hn'.comp hψ).tendsto_atTop) (half_pos (sub_pos.2 hcc)) hp).and
      (h3.eventually_le_const hr)).exists
  have hp' := isTame_add hu hu0 hp (Q.isTame (ε (n (ψ i))))
  refine ⟨ψ i, fun v hv => fieldNorm_fieldDerivative_le_of_gaugeField (he := he) hp' hu hu0 (hk i)
    ((hgood _).2 _).1 (fun v hv => ?_) hv⟩
  have h7 := isSmoothField_fieldDerivative hp'.smooth (hx' i) hv
  have h8 := isSmoothField_fieldDerivative hp.smooth hw' hv
  have h9 := isSmoothField_fieldDerivative hp.smooth (hzs (t (ψ i))) hv
  have h10 := fieldNorm_sub_le he h7 h8 h9 0
  rw [fieldNorm_sub_comm he h8 h9] at h10
  have h11 := fieldNorm_sub_le he h7 h9 (w := 0) ⟨contMDiff_const, contMDiff_const⟩ 0
  rw [sub_zero, sub_zero] at h11
  exact h11.trans ((add_le_add (h10.trans (add_le_add (h5 v hv) (h4 _ (hzs _) h6 v hv)))
    (hpz _ v hv)).trans_eq (by ring))

end FurtherProofs.MonopoleKnot.SliceDatum
