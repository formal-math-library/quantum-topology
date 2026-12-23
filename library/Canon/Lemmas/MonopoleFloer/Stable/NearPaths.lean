/-
Flow lines that converge are near each other as paths of pairs.
-/
import Canon.Lemmas.MonopoleFloer.Limits.FlowLines
import Canon.Lemmas.MonopoleFloer.Push.PathPhases
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart
import Canon.Lemmas.MonopoleFloer.Stable.Basic

/-!
# Nearby flow lines

Let flow lines for smaller and smaller changes of a perturbation converge on the blow-up.  Then they
are near the limit as paths of pairs: the gauge transformations between them depend slowly on the
time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_gradientPair_change`: the gradients converge.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isNearPath`: the paths are near the limit.
-/

open scoped ContDiff Topology
open Filter Manifold MonopoleFloer Set
open FarTopology.InstantonClosed (contMDiff_slice contMDiff_timeDeriv)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E}

/-- The gradients for small changes of the perturbation converge at converging points. -/
theorem tendsto_gradientPair_change (hε : Tendsto ε atTop (𝓝 0)) {c : ℕ → BlownUp D.Slice}
    {c₀ : BlownUp D.Slice} (h : TendsToPair D.frame c c₀) (hc : ∀ i, IsConfiguration D.frame (c i))
    (hc₀ : IsConfiguration D.frame c₀) (m : ℕ) :
    Tendsto (fun i => fieldNorm D.frame m (gradientPair D.isLocalFrameOn D.field
      (D.change Q (ε i)).perturbation (c i) -
        gradientPair D.isLocalFrameOn D.field D.perturbation c₀)) atTop (𝓝 0) := by
  refine (h.tendsto_gradientPair D.contMDiff_field D.field_ne_zero D.isTame Q hε (κ := 0)
    (fun _ => contDiff_const) hc hc₀ (by simp) m).congr fun i => ?_
  have h1 : radialTerm D.frame ((0 : ℕ → ℝ → ℝ) i) = 0 := by
    funext x
    simp [radialTerm]
  rw [h1, add_zero]

/-- **Flow lines which converge are near the limit** as paths of pairs. -/
theorem eventually_isNearPath (hε : Tendsto ε atTop (𝓝 0)) {x y : MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz' : ∀ᶠ n in atTop, ∃ x' y', x'.2 ≠ 0 ∧
      IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation x' y' (z' n))
    (h : MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n t => blowUp D.frame (z' n t))
      fun t => blowUp D.frame (z t)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, IsNearPath D.isLocalFrameOn D.field r z (z' n) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hq (n : ℕ) := (D.change Q (ε n)).isTame
  have h0 := hz.spinor_ne_zero hu hu0 D.isTame hx.spinor_ne_zero
  have hγ := isTrajectory_blowUp hu hu0 D.isTame hz hx hy
    (a := Quot.mk _ ⟨_, hx.isCriticalPoint⟩) (b := Quot.mk _ ⟨_, hy.isCriticalPoint⟩)
    ⟨_, rfl⟩ ⟨_, rfl⟩
  obtain ⟨G, ζ, hG, h1⟩ := h.exists_slow_phase hu hu0 D.isTame hq
    (fun hn h hc hc₀ => tendsto_gradientPair_change (hε.comp hn) h hc hc₀ 0) hγ
      (hz'.mono fun n ⟨x', y', h1, h2⟩ => isTrajectoryOn_blowUp D.isLocalFrameOn hn (fun _ => hq n)
        h2.smooth (fun t _ => h2.flow t) (h2.spinor_ne_zero hu hu0 (hq n) h1))
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_fieldNorm D.isLocalFrameOn
  obtain ⟨K, hK⟩ := hγ.exists_norm_spinor_le
  obtain ⟨c, -, hc⟩ := hγ.2.2.2.1
  obtain ⟨c', -, hc'⟩ := hγ.2.2.2.2
  obtain ⟨R, hR⟩ := exists_norm_le_of_tendsto hγ.1.2.continuous hc'.2.1 hc.2.1
  obtain ⟨δ, hδ, hδr⟩ := exists_pos_mul_lt hr (C + |K| + |R| * C)
  have hCδ : C * δ < r := by
    refine lt_of_le_of_lt ?_ hδr
    rw [add_assoc, add_mul]
    exact le_add_of_nonneg_right (by positivity)
  filter_upwards [h1 2 (min 1 δ) (by positivity), hz'] with n h2 ⟨x', y', h3, h4⟩
  obtain ⟨hG, hζ⟩ := hG n
  have h5 := h4.spinor_ne_zero hu hu0 (hq n) h3
  have h6 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hg (t : ℝ) : (fun y => G n y * Complex.exp (ζ n t y * Complex.I)) ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup hG ⟨h6.comp_contMDiff (hζ.comp (contMDiff_const.prodMk contMDiff_id)),
      fun y => Complex.norm_exp_ofReal_mul_I _⟩
  refine ⟨fun t y => G n y * Complex.exp (ζ n t y * Complex.I), contDiff_mul.comp_contMDiff
    ((hG.1.comp contMDiff_snd).prodMk_space (h6.comp_contMDiff hζ)), fun t => ⟨hg t, fun p => ?_⟩⟩
  obtain ⟨h7, h8, h9⟩ := h2 t
  have hm1 := min_le_left 1 δ
  have hm2 := min_le_right 1 δ
  set m := min 1 δ
  have hc := hγ.2.1 t
  have hc' := (isConfiguration_blowUp D.isLocalFrameOn (isSmoothField_slice h4.smooth t)
    (h5 t)).1.gauge hn (hg t) hu0
  rw [← blowDown_blowUp D.isLocalFrameOn (isSmoothField_slice h4.smooth t) (h5 t), ← blowDown_gauge,
    ← blowDown_blowUp D.isLocalFrameOn (isSmoothField_slice hz.smooth t) (h0 t)]
  have hR := hR t
  have hK := hK t p
  set c := blowUp D.frame (z t)
  set c' := (blowUp D.frame (z' n t)).gauge D.isLocalFrameOn D.field _
  obtain ⟨h10, h11⟩ := hC (c'.form - c.form, c'.spinor - c.spinor)
    ⟨hc'.1.1.sub hc.1.1, hc'.1.2.sub hc.1.2⟩ p
  have h13 {x : ℝ} (hx : x < m) : C * x < r :=
    (mul_le_mul_of_nonneg_left (hx.le.trans hm2) hC0).trans_lt hCδ
  refine ⟨?_, ?_, ?_⟩
  · have h14 : ContDiff ℝ ∞ fun s => ζ n s p :=
      (hζ.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have h15 := ((((h14.differentiable (by simp) t).hasDerivAt.ofReal_comp).mul_const
      Complex.I).cexp).const_mul (G n p)
    have h16 := (hC (fun y _ => deriv (fun s => ζ n s y) t, 0) ⟨contMDiff_pi_space.2 fun _ =>
      contMDiff_slice (contMDiff_timeDeriv hζ) t, contMDiff_const⟩ p).1
    rw [pi_norm_const] at h16
    rw [h15.deriv, norm_mul, hG.2, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul,
      Complex.norm_real, Complex.norm_I, one_mul, one_mul, mul_one]
    exact h16.trans_lt (h13 h7)
  · exact h10.trans_lt (h13 h8)
  · have h14 : (c'.blowDown - c.blowDown).2 p =
        (c'.radius - c.radius) • c'.spinor p + c.radius • (c'.spinor - c.spinor) p := by
      simp [BlownUp.blowDown, sub_smul, smul_sub]
    have h15 : ‖(c'.spinor - c.spinor) p‖ ≤ C * m := h11.trans (mul_le_mul_of_nonneg_left h8.le hC0)
    have h16 : ‖c'.spinor p‖ ≤ |K| + C := (norm_le_norm_add_norm_sub' _ (c.spinor p)).trans
      (add_le_add (hK.trans (le_abs_self K)) (h15.trans (mul_le_of_le_one_right hC0 hm1)))
    rw [h14]
    refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ hδr)
    rw [norm_smul, norm_smul]
    have h17 : ‖c'.radius - c.radius‖ * ‖c'.spinor p‖ ≤ δ * (|K| + C) :=
      mul_le_mul (h9.le.trans hm2) h16 (norm_nonneg _) hδ.le
    have h18 : ‖c.radius‖ * ‖(c'.spinor - c.spinor) p‖ ≤ |R| * (C * δ) :=
      mul_le_mul (hR.trans (le_abs_self R)) (h15.trans (mul_le_mul_of_nonneg_left hm2 hC0))
        (norm_nonneg _) (abs_nonneg R)
    linarith

end FurtherProofs.MonopoleKnot.SliceDatum
