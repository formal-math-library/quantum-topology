/-
Lines in Coulomb gauge between the monopoles of an isolated system.
-/
import Canon.Lemmas.MonopoleFloer.Limits.GaugeEnds
import Canon.Lemmas.MonopoleFloer.Limits.Heights
import Canon.Lemmas.MonopoleFloer.Push.RadialTame
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.BrokenLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Exponentials
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.OrientedFrame
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Lines between the monopoles of an isolated system

Lines on the blow-up in Coulomb gauge, whose ends are near an isolated system of monopoles, lie over
flow lines between gauge transforms of these monopoles.  So the flow between their ends is positive
if they move.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.systemLines D x ρ A M L`: the lines.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_isTrajectory`: **the flow lines**
  below them.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_isDescending`: a height.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)
open SpectralFlow (SolvableOperator)
open SemilinearFlow (IsCircleAction)
open BrokenLines (IsDescending)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The lines on the blow-up in Coulomb gauge, with constants `M` and `L`, whose pairs are near the
system `x` in the end, up to `ρ`, and along which the functional falls by at most `A`. -/
def systemLines (D : SliceDatum) {G : Type*} (x : G → MonopoleFloer.Field D.Slice) (ρ A M L : ℝ) :
    Set (ℝ → FrameFields D.orientedFrame.isFrame SpinorPair) :=
  {v | ∃ w, IsRatedLine D.field D.perturbation M L D.perturbation v w ∧
    (∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈
      nearPairs D.isLocalFrameOn D.field x ρ) ∧
    ∀ s t, D.functional (extendedSection.symm ⇑(w s)).2 -
      D.functional (extendedSection.symm ⇑(w t)).2 ≤ A}

variable {D : SliceDatum} {G : Type*} {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x)
include h

/-- Flow lines which move between gauge transforms of the monopoles have positive flow. -/
theorem IsIsolatedSystem.one_le_flow_gaugeField {m m' : G} {g g' : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (hg' : g' ∈ gaugeGroup D.Slice)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation
      (gaugeField D.isLocalFrameOn D.field g (x m))
      (gaugeField D.isLocalFrameOn D.field g' (x m')) z)
    (hA : D.functional (gaugeField D.isLocalFrameOn D.field g (x m)) ≤
      D.functional (gaugeField D.isLocalFrameOn D.field g' (x m')) + A)
    (h0 : ∃ t, z t ≠ gaugeField D.isLocalFrameOn D.field g (x m)) :
    1 ≤ D.flow (gaugeField D.isLocalFrameOn D.field g (x m))
      (gaugeField D.isLocalFrameOn D.field g' (x m')) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hk := inv_mem_gaugeGroup hg
  have hs (m : G) := (h.isNondegenerate m).1.smooth
  have hgs := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg (hs m)
  have hgs' := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg' (hs m')
  have h1 := hz.gaugeField hu hu0 D.isTame hgs hgs' hk
  have h2 := D.functional_gaugeField_sub hgs hgs' hk
  have h3 := flow_gaugeField_gaugeField (D := D) hk hgs hgs'
  have h4 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hg (x m)
  rw [h4, gaugeField_gaugeField hu0 hk hg'] at h1 h2 h3
  rw [← h3]
  refine h.one_le_flow (mul_mem_gaugeGroup hg' hk) h1 (by linarith) (h0.imp fun t ht h5 => ht ?_)
  have h6 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hk (z t)
  simp only [inv_inv] at h6
  rw [← h6, h5]

variable {a : G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  (ha : ∀ m, (a m).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m)))
include ha

/-- The monopoles of an isolated system represent different classes. -/
theorem IsIsolatedSystem.injective : Function.Injective a := fun m m' hm => by
  obtain ⟨g, hg, h1⟩ := (ha m).areGaugeEquivalent D.field_ne_zero (hm ▸ ha m')
  refine h.eq_of_gaugeField hg ?_
  have h2 (m : G) := blowDown_blowUp D.isLocalFrameOn (h.isNondegenerate m).1.smooth
    (h.isNondegenerate m).1.spinor_ne_zero
  rw [← h2 m', h1, blowDown_gauge, h2]

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields D.orientedFrame.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => D.perturbation + Q.map ε) N)
  {ρ₀ : ℝ} (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
    IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
      ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m) {ρ : ℝ} (hρ : ρ < ρ₀)
  (hM : IsMorse D.isLocalFrameOn D.field D.perturbation (nearPairs D.isLocalFrameOn D.field x ρ))
include hF hρ₀ hρ hM

/-- **Lines whose ends are near an isolated system** lie over flow lines between gauge transforms of
its monopoles. -/
theorem IsIsolatedSystem.exists_isTrajectory {M L : ℝ}
    {v : ℝ → FrameFields D.orientedFrame.isFrame SpinorPair} (hv : v ∈ D.systemLines x ρ A M L) :
    ∃ (γ : ℝ → BlownUp D.Slice) (θ : ℝ → D.Slice → ℝ) (m m' : G) (g g' : D.Slice → ℂ)
      (z z' : FrameFields D.orientedFrame.isFrame SpinorPair), g ∈ gaugeGroup D.Slice ∧
      g' ∈ gaugeGroup D.Slice ∧ IsCoulombPath D.field γ θ v ∧
      IsCoulombGauge D.isLocalFrameOn D.field γ θ ∧
      IsTrajectory D.isLocalFrameOn D.field D.perturbation (a m) (a m') γ ∧
      (∀ t, 0 < (γ t).radius) ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation
        (gaugeField D.isLocalFrameOn D.field g (x m))
        (gaugeField D.isLocalFrameOn D.field g' (x m')) (fun t => (γ t).blowDown) ∧
      D.functional (gaugeField D.isLocalFrameOn D.field g (x m)) ≤
        D.functional (gaugeField D.isLocalFrameOn D.field g' (x m')) + A ∧
      (a m).IsRestPoint (e := D.orientedFrame) z ∧ (a m').IsRestPoint (e := D.orientedFrame) z' ∧
      D.flow (belowTriple D.frame (extendedSection.symm ⇑z)).2
        (belowTriple D.frame (extendedSection.symm ⇑z')).2 =
          D.flow (gaugeField D.isLocalFrameOn D.field g (x m))
            (gaugeField D.isLocalFrameOn D.field g' (x m')) ∧
      ((∀ t, v t = v 0) ∨ 1 ≤ D.flow (gaugeField D.isLocalFrameOn D.field g (x m))
        (gaugeField D.isLocalFrameOn D.field g' (x m'))) ∧
      ∀ k, Tendsto (fun t => hT.embed k (v t)) atBot (𝓝 (hT.embed k z)) ∧
        Tendsto (fun t => hT.embed k (v t)) atTop (𝓝 (hT.embed k z')) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  by_contra hG
  obtain ⟨w, hv, hΩ, hA⟩ := hv
  obtain ⟨γ, θ, b, b', z, z', h1, h2, h3, hz, hz', -, -, hl⟩ :=
    hv.exists_limits (e := D.orientedFrame) hu hu0 D.isTame hF hM hΩ
  obtain ⟨c, hc, hγc⟩ := h3.2.2.2.1
  obtain ⟨c', hc', hγc'⟩ := h3.2.2.2.2
  have hP := isFlowLine_blowDown hu hu0 D.isTame h3 hc.1.1 hc'.1.1 hγc hγc'
  have hPs := isSmoothField_slice hP.smooth
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  -- the pairs below the line
  have hw (t : ℝ) : (extendedSection.symm ⇑(w t)).2 = gaugeField D.isLocalFrameOn D.field
      (fun y => Complex.exp (θ t y * Complex.I)) (γ t).blowDown := by
    have h4 := h1.pairPoint_eq (e := D.orientedFrame) hn hu0 h3.2.1 t
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply, ← blowDown_gauge]
    exact congrArg BlownUp.blowDown h4
  have hθ (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (θ t) :=
    h1.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hPA (s t : ℝ) : D.functional (γ s).blowDown - D.functional (γ t).blowDown ≤ A := by
    have h4 := hA s t
    rwa [hw, hw, functional_gaugeField_exp (hPs s) (hθ s),
      functional_gaugeField_exp (hPs t) (hθ t)] at h4
  have hPf : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) univ
      fun t => (γ t).blowDown := ⟨hP.smooth, fun t _ => hP.flow t⟩
  have hPE (s t : ℝ) (hst : s ≤ t) :
      ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 (fun t => (γ t).blowDown) τ) ^ 2 ≤ 4 * A :=
    (integral_fieldNorm_sq_le hst (hPf.mono (subset_univ _))).trans
      (mul_le_mul_of_nonneg_left (hPA s t) (by norm_num))
  have hPΩ : ∀ᶠ t in atBot ⊔ atTop, (γ t).blowDown ∈ nearPairs D.isLocalFrameOn D.field x ρ :=
    hΩ.mono fun t ht => by
      have h4 := hM.gaugeField_mem _ (inv_mem_gaugeGroup (h1.mem_gaugeGroup t)) _ ht
      rwa [hw, gaugeField_inv_gaugeField hu0 (h1.mem_gaugeGroup t)] at h4
  obtain ⟨m, g, hg, h4⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 D.isTame hρ₀ hρ hM hPf hPE
    (.inl rfl) univ_mem (eventually_sup.1 hPΩ).1
  obtain ⟨m', g', hg', h4'⟩ := exists_tendsToField_of_mem_nearPairs hu hu0 D.isTame hρ₀ hρ hM hPf
    hPE (.inr rfl) univ_mem (eventually_sup.1 hPΩ).2
  have h5 := hP.tendsto_atBot.eq h4
  have h5' := hP.tendsto_atTop.eq h4'
  -- the classes of the limits
  have key {b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
      {c : BlownUp D.Slice} (hc : b.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation c)
      {m : G} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
      (h5 : c.blowDown = gaugeField D.isLocalFrameOn D.field g (x m)) : c.radius ≠ 0 ∧ b = a m := by
    have h6 : c.radius ≠ 0 := fun h0 => (h.isNondegenerate m).1.spinor_ne_zero
      (funext fun y => norm_eq_zero.1 (by
        rw [← norm_gaugeField_snd D.isLocalFrameOn hu0 hg, ← h5]
        simp [BlownUp.blowDown, h0]))
    have h7 := (ha m).gauge hu hu0 D.isTame hg
    rw [← blowUp_gaugeField hu0 hg, ← h5, blowUp_blowDown hc.1.1 h6] at h7
    exact ⟨h6, hc.unique h7⟩
  obtain ⟨h6, rfl⟩ := key hc hg h5
  obtain ⟨-, rfl⟩ := key hc' hg' h5'
  have hr := radius_pos_of_isTrajectory hu hu0 D.isTame h3 hc.1.1 h6 hγc
  -- the flow between them
  have hj := isJetScale_freeOperator (e := D.orientedFrame) hu hu0 hn hT
  obtain ⟨f, hf, h7⟩ := h2.exists_pairPoint_eq (e := D.orientedFrame) hj hu0 h1 h3.2.1 (.inl rfl)
    hc.1.1 hγc (hl 0).1
  obtain ⟨f', hf', h7'⟩ := h2.exists_pairPoint_eq (e := D.orientedFrame) hj hu0 h1 h3.2.1 (.inr rfl)
    hc'.1.1 hγc' (hl 0).2
  rw [h5, h5'] at hP
  have hgs := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg (hxs m)
  have hgs' := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg' (hxs m')
  have hflow : D.flow (belowTriple D.frame (extendedSection.symm ⇑z)).2
      (belowTriple D.frame (extendedSection.symm ⇑z')).2 =
        D.flow (gaugeField D.isLocalFrameOn D.field g (x m))
          (gaugeField D.isLocalFrameOn D.field g' (x m')) := by
    change D.flow (pairPoint D.frame (extendedSection.symm ⇑z).2).blowDown
      (pairPoint D.frame (extendedSection.symm ⇑z').2).blowDown = _
    rw [h7, h7', blowDown_gauge, blowDown_gauge, h5, h5',
      flow_gaugeField_exp_gaugeField_exp hgs hf hgs' hf']
  have h8 := D.tendsto_functional hPs hgs
    ((tendsToField_iff D.isLocalFrameOn hPs hgs).1 hP.tendsto_atBot)
  have h8' := D.tendsto_functional hPs hgs'
    ((tendsToField_iff D.isLocalFrameOn hPs hgs').1 hP.tendsto_atTop)
  have h9 : D.functional (gaugeField D.isLocalFrameOn D.field g (x m)) ≤
      D.functional (gaugeField D.isLocalFrameOn D.field g' (x m')) + A :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (h8'.add_const A) fun t =>
      le_of_tendsto' h8 fun s => sub_le_iff_le_add'.1 (hPA s t)
  refine hG ⟨γ, θ, m, m', g, g', z, z', hg, hg', h1, h2, h3, hr, hP, h9, hz, hz', hflow, ?_, hl⟩
  by_cases h10 : ∃ t, (γ t).blowDown ≠ gaugeField D.isLocalFrameOn D.field g (x m)
  · exact .inr (h.one_le_flow_gaugeField hg hg' hP h9 h10)
  · push Not at h10
    refine .inl (hv.eq_of_forall_eq (e := D.orientedFrame) hu hu0 D.isTame h3 (fun t => ?_) fun t =>
      ⟨_, h1.mem_gaugeGroup t, h1.pairPoint_eq (e := D.orientedFrame) hn hu0 h3.2.1 t⟩)
    rw [← blowUp_blowDown (h3.2.1 t) (hr t).ne', h10 t, ← h10 0,
      blowUp_blowDown (h3.2.1 0) (hr 0).ne']

/-- **A height falls along the lines** whose ends are near an isolated system. -/
theorem IsIsolatedSystem.exists_isDescending [Finite G] (M L : ℝ) (hJ : IsCircleAction b lam J) :
    ∃ H, IsDescending (classOrbits hT hJ (range a))
      ((fun v t => orbitPoint hJ hT (v t)) '' D.systemLines x ρ A M L) H := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  let H : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation → ℝ :=
    Function.extend a (fun m => D.functional (x m) + 2 * Real.pi ^ 2 * D.flow (x m) 0) 0
  have hH (m : G) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
      IsSmoothField (gaugeField D.isLocalFrameOn D.field g (x m)) ∧
        H (a m) = D.functional (gaugeField D.isLocalFrameOn D.field g (x m)) +
          2 * Real.pi ^ 2 * D.flow (gaugeField D.isLocalFrameOn D.field g (x m)) 0 := by
    have h1 := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg (hxs m)
    have h2 := flow_gaugeField (D := D) hg (hxs m)
    have h3 := congrArg (Int.cast : ℤ → ℝ) (flow_add (D := D) (hxs m) h1 h0)
    push_cast at h3
    refine ⟨h1, ((h.injective ha).extend_apply _ _ m).trans ?_⟩
    linear_combination -2 * Real.pi ^ 2 * h3 + h2
  obtain ⟨H', h1, -⟩ := MonopoleFloer.exists_isDescending (e := D.orientedFrame) (hT := hT)
    (hJ := hJ) hu hu0 D.isTame hF.exists_phase (finite_range a) H
    (V := D.systemLines x ρ A M L) (fun v ⟨w, hv, _⟩ => hv.isSmoothFamily) fun v hv => by
      obtain ⟨γ, θ, m, m', g, g', z, z', hg, hg', -, -, -, -, h2, -, hz, hz', -, h3, hl⟩ :=
        h.exists_isTrajectory ha hF hρ₀ hρ hM hv
      refine ⟨a m, mem_range_self m, a m', mem_range_self m', z, z', hz, hz',
        tendsto_orbitPoint hJ (hl 2).1, tendsto_orbitPoint hJ (hl 2).2,
        h3.symm.imp_left fun h3 => ?_⟩
      obtain ⟨hs, h4⟩ := hH m hg
      obtain ⟨hs', h5⟩ := hH m' hg'
      have h6 := congrArg (Int.cast : ℤ → ℝ) (flow_add (D := D) hs hs' h0)
      have h7 := D.functional_le_of_isFlowLine hs hs' h2
      have h8 : (1 : ℝ) ≤ D.flow (gaugeField D.isLocalFrameOn D.field g (x m))
        (gaugeField D.isLocalFrameOn D.field g' (x m')) := by exact_mod_cast h3
      rw [h4, h5]
      push_cast at h6
      nlinarith [Real.pi_gt_three]
  exact ⟨H', h1⟩

end FurtherProofs.MonopoleKnot.SliceDatum
