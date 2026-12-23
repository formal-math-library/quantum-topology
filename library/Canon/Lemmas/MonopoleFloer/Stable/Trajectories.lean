/-
The trajectories of the Floer complex between the monopoles of a rigid system.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Irreducible
import Canon.Lemmas.MonopoleFloer.Stable.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines

/-!
# The lines of a rigid system

The flow lines of a rigid system of monopoles between two of its points are the trajectories that
the complex of monopole Floer homology counts, if the perturbation is regular.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isFlowLine_of_isTrajectory`: the trajectories
  between the classes of monopoles lie over flow lines.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidSystem.bijOn_rigidTrajectories`: the lines of a
  rigid system.
-/

open Filter MonopoleFloer Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {G ι : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  {lower upper : ι → G} {z : ι → ℝ → MonopoleFloer.Field D.Slice}

/-- Flow lines with the flow one are not constant. -/
theorem exists_ne_of_flow_eq_one {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) (h : D.flow x y = 1) :
    ∃ t, z t ≠ z 0 := by
  by_contra! h0
  have h1 (l : Filter ℝ) : TendsToField D.frame l z (z 0) :=
    ⟨fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε,
      fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε⟩
  rw [hz.tendsto_atBot.eq (h1 _), hz.tendsto_atTop.eq (h1 _),
    flow_self (isSmoothField_slice hz.smooth 0)] at h
  exact zero_ne_one h

/-- The trajectories over the flow lines between two monopoles have the dimension of the flow. -/
theorem hasDimension_blowUp_iff
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame x))
    (hb : b.IsRepresentedBy _ _ _ (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) {n : ℕ} :
    HasDimension D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) n ↔
      D.flow x y = n := by
  have hs := isSmoothField_slice hz.smooth
  have h := hasDimension_iff_flow hD (n := n)
    (isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hz hx hy ha hb)
    ⟨_, ha, (isConfiguration_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero).2⟩
    ⟨_, hb, (isConfiguration_blowUp D.isLocalFrameOn hy.smooth hy.spinor_ne_zero).2⟩
    ha (tendsToPoint_blowUp D.isLocalFrameOn hs hx.smooth hx.spinor_ne_zero hz.tendsto_atBot)
    hb (tendsToPoint_blowUp D.isLocalFrameOn hs hy.smooth hy.spinor_ne_zero hz.tendsto_atTop)
  rwa [blowDown_blowUp D.isLocalFrameOn hx.smooth hx.spinor_ne_zero,
    blowDown_blowUp D.isLocalFrameOn hy.smooth hy.spinor_ne_zero] at h

/-- The trajectories between the classes of two monopoles lie over flow lines. -/
theorem exists_isFlowLine_of_isTrajectory {a b : D.BlownUpClass}
    {x y : MonopoleFloer.Field D.Slice} {γ : ℝ → BlownUp D.Slice}
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hy : IsMonopole D.isLocalFrameOn D.field D.perturbation y)
    (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame x))
    (hb : b.IsRepresentedBy _ _ _ (blowUp D.frame y)) (hγ : IsTrajectory _ _ _ a b γ) :
    ∃ g ∈ gaugeGroup D.Slice, ∃ g' ∈ gaugeGroup D.Slice, ∃ z,
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x
        (gaugeField D.isLocalFrameOn D.field g' y) z ∧
        γ = fun t => blowUp D.frame (gaugeField D.isLocalFrameOn D.field g (z t)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  obtain ⟨g, hg, rfl⟩ := ha.areGaugeEquivalent hu0 hc
  obtain ⟨g', hg', rfl⟩ := hb.areGaugeEquivalent hu0 hc'
  have hx' := hx.gaugeField hq hu0 hn hg
  have hy' := hy.gaugeField hq hu0 hn hg'
  rw [← blowUp_gaugeField hu0 hg] at hc h1
  rw [← blowUp_gaugeField hu0 hg'] at hc' h2
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1.1 hc'.1.1 h1 h2
  rw [blowDown_blowUp D.isLocalFrameOn hx'.smooth hx'.spinor_ne_zero,
    blowDown_blowUp D.isLocalFrameOn hy'.smooth hy'.spinor_ne_zero] at hz
  have hz' := hz.gaugeField hu hu0 hq hx'.smooth hy'.smooth (inv_mem_gaugeGroup hg)
  rw [gaugeField_inv_gaugeField hu0 hg, gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg) hg']
    at hz'
  refine ⟨g, hg, _, mul_mem_gaugeGroup hg' (inv_mem_gaugeGroup hg), _, hz', funext fun t => ?_⟩
  have h3 : (fun p => (g p)⁻¹ * g p) = fun _ => 1 := funext fun p =>
    inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hg.2 p]))
  rw [gaugeField_gaugeField hu0 hg (inv_mem_gaugeGroup hg), h3, gaugeField_one, blowUp_blowDown
    (hγ.2.1 t) (radius_pos_of_isTrajectory hu hu0 hq hγ hc.1.1 ?_ h1 t).ne']
  exact (isConfiguration_blowUp D.isLocalFrameOn hx'.smooth hx'.spinor_ne_zero).2.ne'

/-- **The lines of a rigid system** are the trajectories that the complex counts. -/
theorem IsRigidSystem.bijOn_rigidTrajectories (h : D.IsRigidSystem A x lower upper z)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {m p : G}
    {a b : D.BlownUpClass}
    (ha : a.IsRepresentedBy _ _ _ (blowUp D.frame (x m)))
    (hb : b.IsRepresentedBy _ _ _ (blowUp D.frame (x p))) :
    BijOn (fun i => unparametrisedOrbit D.isLocalFrameOn D.field fun t => blowUp D.frame (z i t))
      {i | lower i = m ∧ upper i = p} (rigidTrajectories _ _ _ a b) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hx := h.isMonopole
  have hxg (m : G) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) := (hx m).gaugeField hq hu0 hn hg
  have hne (m : G) := (hx m).spinor_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rintro i ⟨rfl, rfl⟩
    obtain ⟨g, hg, hz, hf⟩ := h.isFlowLine i
    have hb' := (isRepresentedBy_blowUp_iff hu0 (hx (upper i)) (hxg _ hg) hb).2 ⟨g, hg, rfl⟩
    obtain ⟨t, ht⟩ := exists_ne_of_flow_eq_one hz hf
    exact ⟨_, isTrajectory_blowUp hu hu0 hq hz (hx _) (hxg _ hg) ha hb', fun hc =>
      ht ((isConstantModuloGauge_blowUp_iff hu hu0 hq hz (hne _)).1 hc t),
      (hasDimension_blowUp_iff hD (hx _) (hxg _ hg) ha hb' hz).2 (mod_cast hf), rfl⟩
  · rintro i ⟨hi, hi'⟩ j ⟨rfl, rfl⟩ hij
    obtain ⟨g, hg, hz, hf⟩ := h.isFlowLine j
    obtain ⟨_, -, hz', -⟩ := h.isFlowLine i
    obtain ⟨s, g', hg', h1⟩ := (unparametrisedOrbit_blowUp_eq_iff hu hu0 hq hz' (hne _) hz
      (hne _)).1 hij
    obtain ⟨t, ht⟩ := exists_ne_of_flow_eq_one hz hf
    refine (h.existsUnique hg hz (h.functional_lt hg hf).le hf.le ?_).unique ⟨g', hg', s, h1⟩
      ⟨_, const_mem_gaugeGroup norm_one, 0, fun t => by rw [gaugeField_one, add_zero]⟩
    by_contra! h0
    exact ht ((h0 t).trans (h0 0).symm)
  · rintro _ ⟨γ, hγ, hc, hd, rfl⟩
    obtain ⟨g, hg, g', hg', w, hw, rfl⟩ :=
      exists_isFlowLine_of_isTrajectory (hx m) (hx p) ha hb hγ
    have hw' := hw.gaugeField hu hu0 hq (hx m).smooth (hxg p hg').smooth hg
    have ha' := (isRepresentedBy_blowUp_iff hu0 (hx m) (hxg m hg) ha).2 ⟨g, hg, rfl⟩
    have hy := (hxg p hg').gaugeField hq hu0 hn hg
    have hb' := (isRepresentedBy_blowUp_iff hu0 (hx p) hy hb).2
      ⟨_, mul_mem_gaugeGroup hg' hg, gaugeField_gaugeField hu0 hg hg' _⟩
    have hf := (hasDimension_blowUp_iff hD (hxg m hg) hy ha' hb' hw').1 hd
    rw [flow_gaugeField_gaugeField hg (hx m).smooth (hxg p hg').smooth, Nat.cast_one] at hf
    obtain ⟨t, ht⟩ := exists_ne_of_flow_eq_one hw hf
    obtain ⟨i, ⟨g₂, hg₂, s, h1⟩, -⟩ := h.existsUnique hg' hw (h.functional_lt hg' hf).le hf.le <| by
      by_contra! h0
      exact ht ((h0 t).trans (h0 0).symm)
    obtain ⟨g₁, hg₁, hz, -⟩ := h.isFlowLine i
    have hs := isSmoothField_slice hz.smooth
    obtain rfl : w = fun t => gaugeField D.isLocalFrameOn D.field g₂ (z i (t + s)) := funext h1
    have h2 := (hz.tendsto_atBot.comp (tendsto_atBot_add_const_right _ s tendsto_id)).gaugeField hn
      hg₂ (fun t => hs _) (hx _).smooth
    have h3 := (hz.tendsto_atTop.comp (tendsto_atTop_add_const_right _ s tendsto_id)).gaugeField hn
      hg₂ (fun t => hs _) (hxg _ hg₁).smooth
    refine ⟨i, ⟨h.eq_of_gaugeField hg₂ (h2.eq hw.tendsto_atBot), ?_⟩,
      (unparametrisedOrbit_blowUp_eq_iff hu hu0 hq hz (hne _) hw' (hxg m hg).spinor_ne_zero).2
        ⟨s, _, mul_mem_gaugeGroup hg₂ hg, fun t => gaugeField_gaugeField hu0 hg hg₂ _⟩⟩
    have h4 := congrArg (gaugeField D.isLocalFrameOn D.field fun y => (g' y)⁻¹)
      (h3.eq hw.tendsto_atTop)
    rw [gaugeField_inv_gaugeField hu0 hg', gaugeField_gaugeField hu0 hg₂ hg₁,
      gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg') (mul_mem_gaugeGroup hg₁ hg₂)] at h4
    exact h.eq_of_gaugeField
      (mul_mem_gaugeGroup (mul_mem_gaugeGroup hg₁ hg₂) (inv_mem_gaugeGroup hg')) h4

end FurtherProofs.MonopoleKnot.SliceDatum
