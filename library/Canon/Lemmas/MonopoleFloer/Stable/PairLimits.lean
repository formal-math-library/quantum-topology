/-
Limits of the pairs on flow lines for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LimitLines

/-!
# Limits of pairs for small changes of the perturbation

Let flow lines of bounded energy run between monopoles near an isolated system, for smaller and
smaller changes of the perturbation.  Up to gauge transformations their pairs at time zero
subconverge to a pair on a flow line between monopoles of the system.  The flow between the ends
does not rise.  If it stays the same, then the flow lines converge uniformly in the time.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_tendsToPair`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction)
open SpectralFlow (SolvableOperator)
open Relation (TransGen)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E}
  {G : Type*} [Finite G] {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x)
  {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {x' : ℕ → G → MonopoleFloer.Field D.Slice}
  (hx' : ∀ n m, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m))
  (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0))
  {m m' : G} {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  {y : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hy : ∀ n, IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m)
    (gaugeField D.isLocalFrameOn D.field (g n) (x' n m')) (y n))
  (hA : ∀ n, (D.change Q (ε n)).functional (x' n m) ≤
    (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field (g n) (x' n m')) + A)
include h hε hx' hx hg hy hA

/-- **Limits of the pairs on flow lines for small changes.** -/
theorem IsIsolatedSystem.exists_tendsToPair : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (∃ L, ∀ n t, |rate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (y (φ n) t))| ≤ L) ∧
    ∃ (m₀ m₁ : G) (g₀ g₁ : D.Slice → ℂ) (z : ℝ → MonopoleFloer.Field D.Slice),
      g₀ ∈ gaugeGroup D.Slice ∧ g₁ ∈ gaugeGroup D.Slice ∧
      IsFlowLine D.isLocalFrameOn D.field D.perturbation
        (gaugeField D.isLocalFrameOn D.field g₀ (x m₀))
        (gaugeField D.isLocalFrameOn D.field g₁ (x m₁)) z ∧
      (∃ k : ℕ → D.Slice → ℂ, (∀ n, k n ∈ gaugeGroup D.Slice) ∧ TendsToPair D.frame (fun n =>
        (blowUp D.frame (y (φ n) 0)).gauge D.isLocalFrameOn D.field (k n))
          (blowUp D.frame (z 0))) ∧
      ∀ n, D.flow (gaugeField D.isLocalFrameOn D.field g₀ (x m₀))
          (gaugeField D.isLocalFrameOn D.field g₁ (x m₁)) ≤ (D.change Q (ε (φ n))).flow
            (x' (φ n) m) (gaugeField D.isLocalFrameOn D.field (g (φ n)) (x' (φ n) m')) ∧
        ((D.change Q (ε (φ n))).flow (x' (φ n) m)
            (gaugeField D.isLocalFrameOn D.field (g (φ n)) (x' (φ n) m')) ≤
          D.flow (gaugeField D.isLocalFrameOn D.field g₀ (x m₀))
            (gaugeField D.isLocalFrameOn D.field g₁ (x m₁)) → m₀ = m ∧ m₁ = m' ∧
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field
            (fun n t => blowUp D.frame (y (φ n) t)) fun t => blowUp D.frame (z t)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.orientedFrame.isFrame D.field hu hu0
  have hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn) :=
    solvableOperator_freeOperator (e := D.orientedFrame) hu hu0 hn
  have hj := isJetScale_freeOperator (e := D.orientedFrame) hu hu0 hn hT
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  obtain ⟨ρ₀, hρ₀0, hρ₀, hM⟩ := exists_isMorse_nearPairs hu hu0 D.isTame
    fun m => (h.isNondegenerate m).isMorseAt
  have hρ' : ρ₀ / 4 < ρ₀ := by linarith
  replace hM := hM (ρ₀ / 4) hρ'
  obtain ⟨a, ha⟩ : ∃ a : G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation,
      ∀ m, (a m).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m)) :=
    ⟨fun m => Quot.mk _ ⟨_, (h.isNondegenerate m).1.isCriticalPoint⟩, fun m => ⟨_, rfl⟩⟩
  -- lines in Coulomb gauge
  obtain ⟨ι, β, lam, J, N', hF⟩ :=
    exists_isCoulombFlow (e := D.orientedFrame) hu hu0 (hT := hT) D.isTame Q 1
  have hJ := (hF.isCircleAction (e := D.orientedFrame) hu hu0 fun ε =>
    isTame_add hu hu0 D.isTame (Q.isTame ε)).1
  obtain ⟨φ, hφ, M, L, R, M', N, τ, k, θ, v, w, z, z', z₀, z₁, haz₀, haz₁, hz, hnear, hv⟩ :=
    h.exists_subseq_lines hF ha hε hx' hx hg hy hA hρ₀0 hρ₀ hM
  choose hk hkv hr hvM hwA hflow hlim using hv
  have hε' := hε.comp hφ.tendsto_atTop
  -- they subconverge
  obtain ⟨χ, hχ, v', hv', hlim'⟩ := exists_subseq_systemLines hε' hxs hr hnear hwA (hT := hT)
    strictMono_id (σ := fun _ => 0) (M' := M') fun n => hvM n 0
  obtain ⟨γ, θ', m₀, m₁, g₀, g₁, y₀, y₁, hg₀, hg₁, hγv, hγθ, hγ, hγr, hγf, hγA, hy₀, hy₁, hγflow,
    -, hl⟩ := h.exists_isTrajectory ha hF hρ₀ hρ' hM hv'
  simp only [id, zero_add] at hlim'
  -- the limit lies between the limits of the ends
  obtain ⟨H, hW⟩ := h.exists_isDescending ha hF hρ₀ hρ' hM M L hJ
  obtain ⟨d, hd, hstep⟩ := h.exists_forall_isStep_lt (hJ := hJ) ha hF hρ₀ hρ' hM M L
  have hP {m : G} {z : FrameFields D.orientedFrame.isFrame SpinorPair}
      (hz : (a m).IsRestPoint (e := D.orientedFrame) z) :
      orbitPoint hJ hT z ∈ classOrbits hT hJ (range a) := ⟨z, ⟨_, ⟨m, rfl⟩, hz⟩, rfl⟩
  have hcont (n : ℕ) := continuous_orbitPoint (hJ := hJ) hj (hr (χ n)).isSmoothFamily
  have hsub := subconvergesTo_systemLines (hε'.comp hχ.tendsto_atTop) hxs (fun n => hr (χ n))
    (τ := fun i n => τ i (χ n)) (hχ.tendsto_atTop.eventually hnear) (fun n => hwA (χ n)) (hJ := hJ)
    (hT := hT)
  have hends (n : ℕ) : BrokenLines.RunsBetween (fun t => orbitPoint hJ hT (v (χ n) t))
      (orbitPoint hJ hT (z (χ n))) (orbitPoint hJ hT (z' (χ n))) :=
    ⟨tendsto_orbitPoint hJ (hlim _ 2).1, tendsto_orbitPoint hJ (hlim _ 2).2⟩
  have hz₀ := (tendsto_orbitPoint hJ (hz 2).1).comp hχ.tendsto_atTop
  have hz₁ (r : ℝ) (hr : r > 0) : ∀ᶠ n in atTop, ∃ p ∈ ({orbitPoint hJ hT z₁} : Set _),
      dist (orbitPoint hJ hT (z' (χ n))) p ≤ r :=
    (hχ.tendsto_atTop.eventually (Metric.tendsto_nhds.1 (tendsto_orbitPoint hJ (hz 2).2) r hr)).mono
      fun n hn => ⟨_, rfl, hn.le⟩
  have hB := singleton_subset_iff.2 (hP haz₁)
  have hlo := tendstoLocallyUniformly_orbitPoint (hJ := hJ) (hlim' 2)
  obtain ⟨h1, _, rfl, h2⟩ := BrokenLines.exists_dist_eq_zero_or_transGen hW hcont hsub (hP haz₀) hB
    hends hz₀ hz₁ hlo (hP hy₀) (hP hy₁) ⟨tendsto_orbitPoint hJ (hl 2).1,
      tendsto_orbitPoint hJ (hl 2).2⟩
  have hd' {p p'} (h : TransGen (BrokenLines.IsStep (classOrbits hT hJ (range a))
      ((fun v t => orbitPoint hJ hT (v t)) '' D.systemLines x (ρ₀ / 4) A M L)) p p') :
      d p < d p' := by
    induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  have hs := isSmoothField_belowTriple (D := D)
  have key {z y : FrameFields D.orientedFrame.isFrame SpinorPair}
      (h : dist (orbitPoint hJ hT z) (orbitPoint hJ hT y) = 0 ∨ TransGen (BrokenLines.IsStep
        (classOrbits hT hJ (range a)) ((fun v t => orbitPoint hJ hT (v t)) ''
          D.systemLines x (ρ₀ / 4) A M L)) (orbitPoint hJ hT z) (orbitPoint hJ hT y)) :
      Inseparable (orbitPoint hJ hT z) (orbitPoint hJ hT y) ∧ D.flow
          (belowTriple D.frame (extendedSection.symm ⇑z)).2
          (belowTriple D.frame (extendedSection.symm ⇑y)).2 = 0 ∨
        0 < D.flow (belowTriple D.frame (extendedSection.symm ⇑z)).2
          (belowTriple D.frame (extendedSection.symm ⇑y)).2 := by
    refine h.imp (fun h => ?_) fun h => ?_
    · have h1 := Metric.inseparable_iff.2 h
      exact ⟨h1, (flow_belowTriple_eq hF.exists_phase .rfl h1.symm).trans (flow_self (hs z))⟩
    · have h1 := hd' h
      have h2 := flow_add (D := D) (x := 0) ⟨contMDiff_const, contMDiff_const⟩ (hs z) (hs y)
      rw [hd, hd] at h1
      omega
  replace h1 := key h1
  replace h2 := key h2
  have h3 := flow_add (D := D) (hs z₀) (hs y₀) (hs y₁)
  have h4 := flow_add (D := D) (hs z₀) (hs y₁) (hs z₁)
  have hγb : (fun t => blowUp D.frame (γ t).blowDown) = γ :=
    funext fun t => blowUp_blowDown (hγ.2.1 t) (hγr t).ne'
  have hy' (n : ℕ) := (hx' (φ n) m').gaugeField (D.change Q _).isTame hu0 hn (hg (φ n))
  have hyt (n : ℕ) := isTrajectory_blowUp hu hu0 (D.change Q _).isTame (hy (φ n)) (hx' _ _) (hy' n)
    ⟨(hx' _ _).isCriticalPoint, rfl⟩ ⟨(hy' n).isCriticalPoint, rfl⟩
  refine ⟨φ ∘ χ, hφ.comp hχ, ⟨L, fun n t => ?_⟩, m₀, m₁, g₀, g₁, fun t => (γ t).blowDown, hg₀, hg₁,
    hγf, ?_, fun n => ⟨?_, fun h5 => ?_⟩⟩
  · have h6 := (hr (χ n)).abs_rate_le t
    have h7 (t : ℝ) := ((hyt (χ n)).2.1 t).gauge hn (hk (χ n)) hu0
    rwa [(hkv (χ n)).pairPoint_eq (e := D.orientedFrame) hn hu0 h7,
      rate_gauge hu hu0 D.isTame ((hkv (χ n)).mem_gaugeGroup t) (h7 t).1,
      rate_gauge hu hu0 D.isTame (hk (χ n)) ((hyt (χ n)).2.1 t).1] at h6
  · obtain ⟨w', hw', -, -⟩ := hv'
    have h6 := tendsToPair_pairPoint (e := D.orientedFrame) hj
      (fun k => BrokenLines.tendsto_at (hlim' k) 0) (fun n => (hr _).radius_nonneg _)
      (hw'.radius_nonneg 0)
    have hc (n : ℕ) (t : ℝ) := ((hyt n).2.1 t).gauge hn (hk n) hu0
    rw [hγv.pairPoint_eq (e := D.orientedFrame) hn hu0 hγ.2.1] at h6
    simp only [(hkv _).pairPoint_eq (e := D.orientedFrame) hn hu0 (hc _)] at h6
    have h7 := h6.gauge (he := D.isLocalFrameOn) hu hu0
      (.of_forall fun n => ((hc _ 0).gauge hn ((hkv _).mem_gaugeGroup 0) hu0).1)
      ((hγ.2.1 0).gauge hn (hγv.mem_gaugeGroup 0) hu0).1
      (inv_mem_gaugeGroup (hγv.mem_gaugeGroup 0))
    rw [gauge_inv_gauge hu0 (hγv.mem_gaugeGroup 0), ← congrFun hγb 0] at h7
    simp only [gauge_gauge_point hu0 ((hkv _).mem_gaugeGroup 0) (hk _), gauge_gauge_point hu0
      (inv_mem_gaugeGroup (hγv.mem_gaugeGroup 0)) (mul_mem_gaugeGroup (hk _)
        ((hkv _).mem_gaugeGroup 0))] at h7
    exact ⟨_, fun n => mul_mem_gaugeGroup (mul_mem_gaugeGroup (hk _) ((hkv _).mem_gaugeGroup 0))
      (inv_mem_gaugeGroup (hγv.mem_gaugeGroup 0)), h7⟩
  · rw [← hγflow]
    have := hflow (χ n)
    simp only [Function.comp_apply]
    omega
  · have h6 := hflow (χ n)
    simp only [Function.comp_apply] at h5
    rw [← hγflow] at h5
    have h7 := (h1.resolve_right (by omega)).1
    have h8 := (h2.resolve_right (by omega)).1
    obtain rfl := h.eq_of_inseparable hF ha hy₀ haz₀ h7.symm
    obtain rfl := h.eq_of_inseparable hF ha hy₁ haz₁ h8
    refine ⟨rfl, rfl, ?_⟩
    have h9 := BrokenLines.tendstoUniformly_of_runsBetween hW hcont hsub (hP haz₀) hB hends hz₀ hz₁
      hlo (fun p hp p' hp' h => (hd' h).ne (by rw [hp, hp'])) rfl
      ⟨(tendsto_orbitPoint hJ (hl 2).1).mono_right h7.symm.nhds_eq.le,
        (tendsto_orbitPoint hJ (hl 2).2).mono_right h8.nhds_eq.le⟩
    rw [hγb]
    have h10 := (tendsToPerturbation_change hε').tendsToPath_of_tendstoUniformly
      (e := D.orientedFrame) hu hu0 D.isTame hr ⟨M', .of_forall hvM⟩ hF hyt hk hkv hχ (fun _ => 0)
      hγ hγθ hγv (by simpa only [zero_add] using h9)
      fun k t => by simpa only [zero_add] using BrokenLines.tendsto_at (hlim' k) t
    simpa only [add_zero, Function.comp_apply] using h10

end FurtherProofs.MonopoleKnot.SliceDatum
