/-
Regular flow lines persist if the perturbation moves in a family.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.MonopoleFloer.Stable.NearbyTrajectories
import Canon.Lemmas.MonopoleFloer.Stable.Trajectories

/-!
# Regular flow lines in a family

Let the members of a family of perturbations tend to zero.  A regular flow line between
nondegenerate monopoles, with the flow one, persists if small members are added to the perturbation:
there are regular flow lines which tend to it.  Two sequences of flow lines which tend to it agree
in the end, up to gauge transformations and translations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsToPath`: **existence**.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_exists_gaugeField_eq`: **uniqueness**.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Topology

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  (hq : IsTame he u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily he u E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {x y : Field Y}
  (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
  (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) {z : ℝ → Field Y}
  (hz : IsFlowLine he u q x y z) (hr : IsRegularWithin he u q univ fun t => blowUp e (z t))
  (hd : HasDimension he u q (fun t => blowUp e (z t)) 1) (h0 : ∃ t, z t ≠ z 0)

include hu hu0 hq hε hx hy hz hr hd h0

private theorem exists_tendsToPath_blowUp :
    ((∀ n c, IsCriticalPoint he u (q + Q.map (ε n)) c →
      IsNondegenerate he u (q + Q.map (ε n)) c) →
    ∃ r > 0, ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath he u γ' (fun t => blowUp e (z t)) ∧
      ∀ᶠ n in atTop, (∀ t, r ≤ (γ' n t).radius) ∧
        IsRegularWithin he u (q + Q.map (ε n)) univ (γ' n) ∧
        ∃ a b : CriticalClass he u (q + Q.map (ε n)),
          IsTrajectory he u (q + Q.map (ε n)) a b (γ' n)) ∧
    ∀ γ' : Fin 2 → ℕ → ℝ → BlownUp Y,
      (∀ j, TendsToPath he u (γ' j) fun t => blowUp e (z t)) →
      (∀ j, ∀ᶠ n in atTop, ∃ a b : CriticalClass he u (q + Q.map (ε n)),
        IsTrajectory he u (q + Q.map (ε n)) a b (γ' j n)) →
      ∀ᶠ n in atTop, γ' 1 n ∈ unparametrisedOrbit (e := e) he u (γ' 0 n) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨ι, b, lam, J, N, h⟩ := exists_isCoulombFlow (hn := hn)
    (hT := solvableOperator_freeOperator (e := e) hu hu0 hn) hu hu0 hq Q 1
  have hq0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  rw [← hq0] at hx hy hz hr hd
  have hq' (ε : E) := isTame_add hu hu0 hq (Q.isTame ε)
  have hcl {x : Field Y} (hx : IsMonopole e.isFrame u (q + Q.map 0) x ∧
      IsNondegenerate e.isFrame u (q + Q.map 0) (blowUp e.toFun x)) :
      ∃ a : CriticalClass e.isFrame u (q + Q.map 0), a.IsRepresentedBy _ _ _ (blowUp e.toFun x) ∧
        ∀ c, a.IsRepresentedBy e.isFrame u (q + Q.map 0) c →
          IsNondegenerate e.isFrame u (q + Q.map 0) c := by
    have h1 : CriticalClass.IsRepresentedBy e.isFrame u (q + Q.map 0)
      (Quot.mk _ ⟨_, hx.1.isCriticalPoint⟩) (blowUp e.toFun x) := ⟨hx.1.isCriticalPoint, rfl⟩
    refine ⟨_, h1, fun c hc => ?_⟩
    obtain ⟨g, hg, rfl⟩ := h1.areGaugeEquivalent hu0 hc
    exact hx.2.gauge hu hu0 (hq' 0) hg
  obtain ⟨a, ha, ha'⟩ := hcl hx
  obtain ⟨b, hb, hb'⟩ := hcl hy
  have hγ := isTrajectory_blowUp hu hu0 (hq' 0) hz hx.1 hy.1 ha hb
  have hne : ¬ IsConstantModuloGauge (e := e.toFun) e.isFrame u fun t => blowUp e.toFun (z t) :=
    fun h1 => by
      obtain ⟨t, ht⟩ := h0
      exact ht ((isConstantModuloGauge_blowUp_iff hu hu0 (hq' 0) hz hx.1.spinor_ne_zero).1 h1 t)
  refine ⟨fun hc => ?_, fun γ' => h.eventually_mem_unparametrisedOrbit hu hu0 hq' hγ
    (fun c hc => hc.elim (ha' c) (hb' c)) hr hd hne hε⟩
  -- the radii are bounded from below
  have h1 {x : Field Y} (hx : IsMonopole e.isFrame u (q + Q.map 0) x) :=
    isConfiguration_blowUp e.isFrame hx.smooth hx.spinor_ne_zero
  have hs := isSmoothField_slice hz.smooth
  obtain ⟨K, hK0, hK, hKz⟩ := SemilinearFlow.exists_isCompact_subset_of_tendsto (U := Ioi (0 : ℝ))
    (y := fun t => (blowUp e.toFun (z t)).radius) hγ.1.2.continuous
    (tendsToPoint_blowUp e.isFrame hs hx.1.smooth hx.1.spinor_ne_zero hz.tendsto_atBot).2.1
    (tendsToPoint_blowUp e.isFrame hs hy.1.smooth hy.1.spinor_ne_zero hz.tendsto_atTop).2.1
    (fun t => (isConfiguration_blowUp e.isFrame (hs t)
      (hz.spinor_ne_zero hu hu0 (hq' 0) hx.1.spinor_ne_zero t)).2) (h1 hx.1).2 (h1 hy.1).2
  obtain ⟨r, h2, h3⟩ := hK.exists_isLeast ⟨_, hKz 0⟩
  obtain ⟨γ', h4⟩ := h.exists_tendsToPath hu hu0 hq' hγ (fun c hc => hc.elim (ha' c) (hb' c)) hr hd
    hne hε (hK0 h2) (fun t => h3 (hKz t)) hc
  exact ⟨r / 2, half_pos (hK0 h2), γ', h4⟩

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  {x y : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
  (hr : IsRegularWithin D.isLocalFrameOn D.field D.perturbation univ fun t => blowUp D.frame (z t))
  (h1 : D.flow x y = 1)

include hx hy hz hr h1

omit [CompleteSpace E] in
/-- Regular flow lines with the flow one have dimension one. -/
private theorem hasDimension_one : HasDimension D.isLocalFrameOn D.field D.perturbation
    (fun t => blowUp D.frame (z t)) 1 := by
  have h2 := (isRegularWithin_univ_iff D.contMDiff_field D.field_ne_zero D.isTame hz hx.1 hy.1).1 hr
  exact (hz.hasDimension_iff D.contMDiff_field D.field_ne_zero D.isTame hx hy
    (fun k => IsRegularLine.eq_zero_of_isObstruction D.contMDiff_field D.field_ne_zero D.isTame h2
      hx.1.smooth hy.1.smooth (isSmoothField_slice hz.smooth))
    (isZeroPart_zeroPart hx.1.smooth) (isZeroPart_zeroPart hy.1.smooth)).2 h1.symm

include hε

/-- **Regular flow lines with the flow one persist.** -/
theorem exists_tendsToPath
    (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c →
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c) :
    ∃ z' : ℕ → ℝ → MonopoleFloer.Field D.Slice,
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n t => blowUp D.frame (z' n t))
        (fun t => blowUp D.frame (z t)) ∧
      ∀ᶠ n in atTop, IsRegularWithin D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation univ
        (fun t => blowUp D.frame (z' n t)) ∧ ∃ x' y', (D.change Q (ε n)).IsNondegenerate x' ∧
          (D.change Q (ε n)).IsNondegenerate y' ∧
          IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation x' y' (z' n) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨r, hr0, γ', ⟨g, g', θ, θ', h2, h3, h4, h5⟩, h6⟩ :=
    (exists_tendsToPath_blowUp hu hu0 D.isTame hε hx hy hz hr (hasDimension_one hx hy hz hr h1)
      (exists_ne_of_flow_eq_one hz h1)).1 hc
  have h7 : ∀ᶠ n in atTop, ∀ t, blowUp D.frame (γ' n t).blowDown = γ' n t := by
    filter_upwards [h6] with n ⟨h7, _, a, b, h8⟩ t
    exact blowUp_blowDown (h8.2.1 t) (hr0.trans_le (h7 t)).ne'
  refine ⟨fun n t => (γ' n t).blowDown, ⟨g, g', θ, θ', h2, h3, ?_, fun m s hs => ?_⟩, ?_⟩
  · filter_upwards [h4, h7] with n hn hn'
    simpa only [hn'] using hn
  · filter_upwards [h5 m s hs, h7] with n hn hn'
    simpa only [hn'] using hn
  · filter_upwards [h6, h7] with n ⟨h8, h9, a, b, h10⟩ h11
    have key {c : BlownUp D.Slice} {l : Filter ℝ} [l.NeBot]
        (hc' : IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c)
        (hl : TendsToPoint D.frame l (γ' n) c) : (D.change Q (ε n)).IsNondegenerate c.blowDown := by
      have h12 := hr0.trans_le (ge_of_tendsto' hl.2.1 h8)
      refine ⟨(isCriticalPoint_iff hc'.1 h12.ne').1 hc', ?_⟩
      rw [blowUp_blowDown hc'.1 h12.ne']
      exact hc n c hc'
    obtain ⟨c, ⟨hc₀, -⟩, hl⟩ := h10.2.2.2.1
    obtain ⟨c', ⟨hc₁, -⟩, hl'⟩ := h10.2.2.2.2
    simp only [h11]
    exact ⟨h9, _, _, key hc₀ hl, key hc₁ hl', isFlowLine_blowDown hu hu0 (D.change Q (ε n)).isTame
      h10 hc₀.1 hc₁.1 hl hl'⟩

/-- **Flow lines near a regular one with the flow one** agree in the end, up to gauge
transformations and translations. -/
theorem eventually_exists_gaugeField_eq {z' : Fin 2 → ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz' : ∀ j, MonopoleFloer.TendsToPath D.isLocalFrameOn D.field
      (fun n t => blowUp D.frame (z' j n t)) fun t => blowUp D.frame (z t))
    (h : ∀ j, ∀ᶠ n in atTop, ∃ x' y', (D.change Q (ε n)).IsNondegenerate x' ∧
      (D.change Q (ε n)).IsNondegenerate y' ∧
      IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation x' y' (z' j n)) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice, ∃ s, ∀ t,
      z' 1 n t = gaugeField D.isLocalFrameOn D.field g (z' 0 n (t + s)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  filter_upwards [(exists_tendsToPath_blowUp hu hu0 D.isTame hε hx hy hz hr
    (hasDimension_one hx hy hz hr h1) (exists_ne_of_flow_eq_one hz h1)).2
      (fun j n t => blowUp D.frame (z' j n t)) hz' fun j => (h j).mono fun n ⟨x', y', h2, h3, h4⟩ =>
        ⟨Quot.mk _ ⟨_, h2.1.isCriticalPoint⟩, Quot.mk _ ⟨_, h3.1.isCriticalPoint⟩,
          isTrajectory_blowUp hu hu0 (D.change Q (ε n)).isTame h4 h2.1 h3.1
            ⟨h2.1.isCriticalPoint, rfl⟩ ⟨h3.1.isCriticalPoint, rfl⟩⟩, h 0, h 1]
    with n ⟨s, g, hg, h2⟩ ⟨x', y', h3, _, h4⟩ ⟨x'', y'', h5, _, h6⟩
  exact ⟨g, hg, s, fun t => eq_gaugeField_of_blowUp (isSmoothField_slice h4.smooth _)
    (h4.spinor_ne_zero hu hu0 (D.change Q (ε n)).isTame h3.1.spinor_ne_zero _)
    (isSmoothField_slice h6.smooth t)
    (h6.spinor_ne_zero hu hu0 (D.change Q (ε n)).isTame h5.1.spinor_ne_zero t) (congrFun h2 t)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
