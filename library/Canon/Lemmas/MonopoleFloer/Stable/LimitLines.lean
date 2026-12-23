/-
Limits of flow lines for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryLimits
import Canon.Lemmas.MonopoleFloer.Stable.Flow
import Canon.Lemmas.MonopoleFloer.Stable.RatedLines
import Canon.Lemmas.MonopoleFloer.Stable.UniformLimits

/-!
# Limits of flow lines for small changes of the perturbation

Let flow lines of bounded energy run between monopoles near an isolated system, for smaller and
smaller changes of the perturbation.  If the flow between their ends is at most one and they move
then they subconverge, after translations, to a flow line between monopoles of the system whose flow
is one.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_subseq_lines`: bounded lines in
  Coulomb gauge whose ends converge.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_tendsToPath`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.orientedFrame.isFrame D.field E}
  {G : Type*} [Finite G] {A : ℝ} {x : G → MonopoleFloer.Field D.Slice}
  (h : D.IsIsolatedSystem A x)
include h

omit [Finite G] in
/-- Rest points in the classes of an isolated system lie over nondegenerate monopoles. -/
theorem IsIsolatedSystem.isNondegenerate_belowTriple
    {a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation} {m : G}
    (ha : a.IsRepresentedBy D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m)))
    {z : FrameFields D.orientedFrame.isFrame SpinorPair}
    (hz : a.IsRestPoint (e := D.orientedFrame) z) :
    D.IsNondegenerate (belowTriple D.frame (extendedSection.symm ⇑z)).2 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hx := h.isNondegenerate m
  obtain ⟨g, hg, h1⟩ := ha.areGaugeEquivalent hu0 hz.isRepresentedBy
  have h2 : (belowTriple D.frame (extendedSection.symm ⇑z)).2 =
      gaugeField D.isLocalFrameOn D.field g (x m) :=
    (congrArg BlownUp.blowDown h1).trans (by
      rw [blowDown_gauge, blowDown_blowUp D.isLocalFrameOn hx.1.smooth hx.1.spinor_ne_zero])
  have h3 := hx.1.gaugeField D.isTame hu0 hn hg
  rw [h2]
  exact ⟨h3, h3.isNondegenerate_of_isMorseAt hu hu0 D.isTame
    (hx.isMorseAt.gaugeField hu hu0 D.isTame hg)⟩

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields D.orientedFrame.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => D.perturbation + Q.map ε) N)
  {a : G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
  (ha : ∀ m, (a m).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation (blowUp D.frame (x m)))

include hF ha in
omit [CompleteSpace E] [Finite G] in
/-- Rest points in one orbit lie over the same monopole of the system. -/
theorem IsIsolatedSystem.eq_of_inseparable {hJ : SemilinearFlow.IsCircleAction b lam J} {m m' : G}
    {z z' : FrameFields D.orientedFrame.isFrame SpinorPair}
    (hz : (a m).IsRestPoint (e := D.orientedFrame) z)
    (hz' : (a m').IsRestPoint (e := D.orientedFrame) z')
    (h' : Inseparable (orbitPoint hJ hT z) (orbitPoint hJ hT z')) : m = m' :=
  h.injective ha ((hz.isOrbit (e := D.orientedFrame) D.contMDiff_field D.field_ne_zero
    D.isTame).unique D.contMDiff_field D.field_ne_zero D.isTame hF.exists_phase
      (hz'.isOrbit (e := D.orientedFrame) D.contMDiff_field D.field_ne_zero D.isTame) h')

variable {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {x' : ℕ → G → MonopoleFloer.Field D.Slice}
  (hx' : ∀ n m, IsMonopole D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m))
  (hx : ∀ m k, Tendsto (fun n => fieldNorm D.frame k (x' n m - x m)) atTop (𝓝 0))
  {m m' : G} {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
  {y : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hy : ∀ n, IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n m)
    (gaugeField D.isLocalFrameOn D.field (g n) (x' n m')) (y n))
  (hA : ∀ n, (D.change Q (ε n)).functional (x' n m) ≤
    (D.change Q (ε n)).functional (gaugeField D.isLocalFrameOn D.field (g n) (x' n m')) + A)
include hε hx' hx hg hy hA

include hF ha in
/-- **The flow lines in Coulomb gauge** are bounded, and their ends converge. -/
theorem IsIsolatedSystem.exists_subseq_lines {ρ₀ : ℝ} (hρ₀0 : 0 < ρ₀)
    (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
      IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m)
    (hM : IsMorse D.isLocalFrameOn D.field D.perturbation
      (nearPairs D.isLocalFrameOn D.field x (ρ₀ / 4))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (M L R M' : ℝ) (N : ℕ) (τ : Fin N → ℕ → ℝ)
      (k : ℕ → D.Slice → ℂ) (θ : ℕ → ℝ → D.Slice → ℝ)
      (v w : ℕ → ℝ → FrameFields D.orientedFrame.isFrame SpinorPair)
      (z z' : ℕ → FrameFields D.orientedFrame.isFrame SpinorPair)
      (z₀ z₁ : FrameFields D.orientedFrame.isFrame SpinorPair),
      (a m).IsRestPoint (e := D.orientedFrame) z₀ ∧ (a m').IsRestPoint (e := D.orientedFrame) z₁ ∧
      (∀ k, Tendsto (fun n => hT.embed k (z n)) atTop (𝓝 (hT.embed k z₀)) ∧
        Tendsto (fun n => hT.embed k (z' n)) atTop (𝓝 (hT.embed k z₁))) ∧
      (∀ᶠ n in atTop, ∀ s, (∀ i, R ≤ |s - τ i n|) → ∃ m, IsNearPair D.isLocalFrameOn D.field 0
        (ρ₀ / 4) (extendedSection.symm ⇑(w n s)).2 (x m)) ∧
      ∀ n, k n ∈ gaugeGroup D.Slice ∧ IsCoulombPath D.field (fun t =>
        (blowUp D.frame (y (φ n) t)).gauge D.isLocalFrameOn D.field (k n)) (θ n) (v n) ∧
      IsRatedLine D.field D.perturbation M L (D.change Q (ε (φ n))).perturbation (v n) (w n) ∧
      (∀ t, ‖v n t‖ ≤ M') ∧
      (∀ s t, (D.change Q (ε (φ n))).functional (extendedSection.symm ⇑(w n s)).2 -
        (D.change Q (ε (φ n))).functional (extendedSection.symm ⇑(w n t)).2 ≤ A) ∧
      (D.change Q (ε (φ n))).flow (x' (φ n) m)
          (gaugeField D.isLocalFrameOn D.field (g (φ n)) (x' (φ n) m')) =
        D.flow (belowTriple D.frame (extendedSection.symm ⇑z₀)).2
          (belowTriple D.frame (extendedSection.symm ⇑z₁)).2 ∧
      ∀ k, Tendsto (fun t => hT.embed k (v n t)) atBot (𝓝 (hT.embed k (z n))) ∧
        Tendsto (fun t => hT.embed k (v n t)) atTop (𝓝 (hT.embed k (z' n))) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hj := isJetScale_freeOperator (e := D.orientedFrame) hu hu0 hn hT
  have hJ := (hF.isCircleAction (e := D.orientedFrame) hu hu0 fun ε =>
    isTame_add hu hu0 D.isTame (Q.isTame ε)).1
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  have hρ : 0 < ρ₀ / 4 := by positivity
  have hρ' : ρ₀ / 4 < ρ₀ := by linarith
  obtain ⟨a', ha'⟩ : ∃ a' : ∀ n, G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field
      (D.change Q (ε n)).perturbation, ∀ n m, (a' n m).IsRepresentedBy D.isLocalFrameOn D.field
        (D.change Q (ε n)).perturbation (blowUp D.frame (x' n m)) :=
    ⟨fun n m => Quot.mk _ ⟨_, (hx' n m).isCriticalPoint⟩, fun n m => ⟨_, rfl⟩⟩
  have hxx (m : G) : TendsToPair D.frame (fun n => blowUp D.frame (x' n m))
      (blowUp D.frame (x m)) := by
    have h2 (n : ℕ) := isConfiguration_blowUp D.isLocalFrameOn (hx' n m).smooth
      (hx' n m).spinor_ne_zero
    refine tendsToPair_blowUp D.isLocalFrameOn (fun n => (h2 n).1) (fun n => (h2 n).2.ne') (hxs m)
      (h.isNondegenerate m).1.spinor_ne_zero fun k => ?_
    simpa only [blowDown_blowUp D.isLocalFrameOn (hx' _ m).smooth (hx' _ m).spinor_ne_zero]
      using hx m k
  -- lines in Coulomb gauge
  obtain ⟨φ, hφ, M, L, R, N, τ, k, θ, v, w, c, c', z, z', hnear, hv⟩ :=
    h.exists_subseq_isRatedLine hε (fun n => hx' n m) (fun n => hx' n m') (hx m') hg hy hA hρ₀ hρ
      (by linarith) hM (hT := hT) (fun n => ha' n m) fun n => ha' n m'
  choose hk hkv hr hwA hc hc' hz hz' hzM hzz hlim using hv
  have hε' := hε.comp hφ.tendsto_atTop
  have hp := tendsToPerturbation_change (Q := Q) hε'
  have hrest {m : G} {c : ℕ → BlownUp D.Slice}
      {z : ℕ → FrameFields D.orientedFrame.isFrame SpinorPair}
      (hc : ∀ n, (a' (φ n) m).IsRepresentedBy D.isLocalFrameOn D.field
        (D.change Q (ε (φ n))).perturbation (c n))
      (hz : ∀ n, ⇑(z n) = extendedSection (0, (c n).toPair)) {ψ : ℕ → ℕ}
      (hψ : Tendsto ψ atTop atTop) {z₀ : FrameFields D.orientedFrame.isFrame SpinorPair}
      (h0 : coulombField D.orientedFrame.isFrame D.field 1 D.perturbation
        (extendedSection.symm ⇑z₀) = 0)
      (hr : 0 ≤ (pairPoint D.orientedFrame.toFun (extendedSection.symm ⇑z₀).2).radius)
      (hz₀ : ∀ k, Tendsto (fun n => hT.embed k (z (ψ n))) atTop (𝓝 (hT.embed k z₀))) :
      (a m).IsRestPoint (e := D.orientedFrame) z₀ :=
    (isOrbit_of_tendsto_embed (e := D.orientedFrame) (hJ := hJ) hu hu0 D.isTame (ha m)
      (c := fun n => blowUp D.frame (x' (φ n) m))
      ⟨fun k => ((hxx m).tendsto_fieldNorm k).comp hφ.tendsto_atTop,
        (hxx m).tendsto_radius.comp hφ.tendsto_atTop⟩ (.of_forall fun n => ha' (φ n) m) hc hz hψ h0
      hr hz₀).isRestPoint h0 hr
  -- the starts converge
  obtain ⟨ψ, hψ, z₀, hz₀0, hz₀r, -, hz₀⟩ := hp.exists_subseq_tendsto_end (e := D.orientedFrame) hu
    hu0 D.isTame (hT := hT) hr (.inl rfl) (fun n k => (hlim n k).1) hzM
  have haz₀ := hrest hc hz hψ.tendsto_atTop hz₀0 hz₀r hz₀
  -- the lines are bounded
  obtain ⟨H, hW⟩ := h.exists_isDescending ha hF hρ₀ hρ' hM M L hJ
  obtain ⟨M', hM'⟩ := MonopoleFloer.exists_forall_norm_le (e := D.orientedFrame) hu hu0 hW
    (fun n => (hr (ψ n)).isSmoothFamily) (subconvergesTo_systemLines (hε'.comp hψ.tendsto_atTop) hxs
      (fun n => hr (ψ n)) (τ := fun i n => τ i (ψ n)) (hψ.tendsto_atTop.eventually hnear)
        fun n => hwA (ψ n)) (fun n => hlim (ψ n) 2) (hz₀ 2)
  obtain ⟨χ, hχ, hχM⟩ := extraction_of_eventually_atTop hM'
  have hψχ := hψ.comp hχ
  -- the ends converge
  obtain ⟨ψ', hψ', z₁, hz₁0, hz₁r, -, hz₁⟩ :=
    (hp.comp hψχ.tendsto_atTop).exists_subseq_tendsto_end (e := D.orientedFrame) hu
    hu0 D.isTame (hT := hT) (fun n => hr (ψ (χ n))) (.inr rfl) (fun n k => (hlim _ k).2) (M := M')
    fun n => by
      have h2 := (hlim (ψ (χ n)) 0).2.norm
      simp only [Completion.norm_coe, SolvableOperator.embed_zero] at h2
      exact le_of_tendsto h2 (.of_forall (hχM n))
  have hκ := hψχ.comp hψ'
  have haz₁ := hrest hc' hz' hκ.tendsto_atTop hz₁0 hz₁r hz₁
  replace hz₀ (k : ℕ) := (hz₀ k).comp (hχ.comp hψ').tendsto_atTop
  -- the flow between the limits
  have hflow : ∀ᶠ n in atTop, (D.change Q (ε (φ (ψ (χ (ψ' n)))))).flow
      (c (ψ (χ (ψ' n)))).blowDown (c' (ψ (χ (ψ' n)))).blowDown =
        D.flow (belowTriple D.frame (extendedSection.symm ⇑z₀)).2
          (belowTriple D.frame (extendedSection.symm ⇑z₁)).2 := by
    have hs {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {c : BlownUp D.Slice}
        {a : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field p}
        (hc : a.IsRepresentedBy D.isLocalFrameOn D.field p c) :=
      isSmoothField_blowDown hc.1.1.1
    have key {m : G} {c : ℕ → BlownUp D.Slice}
        {z : ℕ → FrameFields D.orientedFrame.isFrame SpinorPair}
        (hc : ∀ n, (a' (φ n) m).IsRepresentedBy D.isLocalFrameOn D.field
          (D.change Q (ε (φ n))).perturbation (c n))
        (hz : ∀ n, ⇑(z n) = extendedSection (0, (c n).toPair))
        {z₀ : FrameFields D.orientedFrame.isFrame SpinorPair}
        (ha : (a m).IsRestPoint (e := D.orientedFrame) z₀)
        (hz₀ : ∀ k, Tendsto (fun n => hT.embed k (z (ψ (χ (ψ' n))))) atTop (𝓝 (hT.embed k z₀)))
        (k : ℕ) : Tendsto (fun n => fieldNorm D.frame k ((c (ψ (χ (ψ' n)))).blowDown -
          (belowTriple D.frame (extendedSection.symm ⇑z₀)).2)) atTop (𝓝 0) := by
      have h2 (n : ℕ) : pairPoint D.frame (extendedSection.symm ⇑(z n)).2 = c n := by
        rw [hz, LinearEquiv.symm_apply_apply, pairPoint_toPair (hc n).1.1]
      have h3 := tendsToPair_pairPoint (e := D.orientedFrame) hj hz₀
        (fun n => (h2 _).symm ▸ (hc _).1.1.2.1) ha.radius_nonneg
      refine (h3.tendsto_fieldNorm_blowDown D.isLocalFrameOn
        (fun n => isSmoothField_pairPoint (isSmoothExtended_symm (z _).contMDiff).2)
        (isSmoothField_pairPoint (isSmoothExtended_symm z₀.contMDiff).2) k).congr fun n => ?_
      rw [← h2]
      rfl
    exact (h.isNondegenerate_belowTriple (ha m) haz₀).eventually_flow_eq
      (hε'.comp hκ.tendsto_atTop) (h.isNondegenerate_belowTriple (ha m') haz₁) (fun n => hs (hc _))
      (fun n => hs (hc' _)) (key hc hz haz₀ hz₀) (key hc' hz' haz₁ hz₁)
  obtain ⟨κ', hκ', hflow⟩ := extraction_of_eventually_atTop hflow
  have hκκ' := hκ.comp hκ'
  exact ⟨φ ∘ ψ ∘ χ ∘ ψ' ∘ κ', hφ.comp hκκ', M, L, R, M', N, fun i n => τ i (ψ (χ (ψ' (κ' n)))),
    _, _, _, _, _, _, z₀, z₁, haz₀, haz₁, fun k => ⟨(hz₀ k).comp hκ'.tendsto_atTop,
      (hz₁ k).comp hκ'.tendsto_atTop⟩, hκκ'.tendsto_atTop.eventually hnear, fun n => ⟨hk _, hkv _,
        hr _, hχM _, hwA _, (hzz _).symm.trans (hflow n), hlim _⟩⟩

variable (h1 : ∀ n, (D.change Q (ε n)).flow (x' n m)
    (gaugeField D.isLocalFrameOn D.field (g n) (x' n m')) ≤ 1)
  (h0 : ∀ n, ∃ t, y n t ≠ x' n m)
include h1 h0

/-- **Limits of flow lines for small changes.** -/
theorem IsIsolatedSystem.exists_tendsToPath : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (s : ℕ → ℝ) (g₀ : D.Slice → ℂ) (z : ℝ → MonopoleFloer.Field D.Slice),
      g₀ ∈ gaugeGroup D.Slice ∧ IsFlowLine D.isLocalFrameOn D.field D.perturbation (x m)
        (gaugeField D.isLocalFrameOn D.field g₀ (x m')) z ∧
      D.functional (x m) ≤ D.functional (gaugeField D.isLocalFrameOn D.field g₀ (x m')) + A ∧
      D.flow (x m) (gaugeField D.isLocalFrameOn D.field g₀ (x m')) = 1 ∧
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field
        (fun n t => blowUp D.frame (y (φ n) (t + s n))) fun t => blowUp D.frame (z t) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.orientedFrame.isFrame D.field hu hu0
  have hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn) :=
    solvableOperator_freeOperator (e := D.orientedFrame) hu hu0 hn
  have hxs (m : G) := (h.isNondegenerate m).1.smooth
  obtain ⟨ρ₀, hρ₀0, hρ₀, hM⟩ := exists_isMorse_nearPairs hu hu0 D.isTame
    fun m => (h.isNondegenerate m).isMorseAt
  have hρ' : ρ₀ / 4 < ρ₀ := by linarith
  replace hM := hM (ρ₀ / 4) hρ'
  -- the classes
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
  -- they are different
  have hne : ¬ Inseparable (orbitPoint hJ hT z₀) (orbitPoint hJ hT z₁) := fun h2 => by
    obtain rfl := h.eq_of_inseparable hF ha haz₀ haz₁ h2
    obtain ⟨i, h3⟩ : ∃ i, (D.change Q (ε i)).flow (x' i m)
        (gaugeField D.isLocalFrameOn D.field (g i) (x' i m)) = 0 :=
      ⟨_, (hflow 0).trans ((flow_belowTriple_eq hF.exists_phase .rfl h2.symm).trans
        (flow_self (isSmoothField_belowTriple z₀)))⟩
    have hs := (hx' i m).smooth
    have h4 := flow_gaugeField (D := D.change Q (ε i)) (hg i) hs
    rw [h3, Int.cast_zero, mul_zero, eq_comm, sub_eq_zero] at h4
    have h5 := (D.change Q (ε i)).eq_of_functional_eq hs
      (isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hg i) hs) (hy i) h4
    obtain ⟨t, ht⟩ := h0 i
    refine ht ((h5 t).trans ((hy i).tendsto_atBot.eq ?_).symm)
    exact ⟨fun v ε hε => .of_forall fun τ q => by simpa [h5 τ] using hε,
      fun v ε hε => .of_forall fun τ q => by simpa [h5 τ] using hε⟩
  -- translates subconverge
  obtain ⟨κ, hκκ, s, v', hv', hrun, hunif, hlim'⟩ := h.exists_subseq_tendstoUniformly
    hε' ha hF hρ₀ hρ' hM hr hnear hwA (fun n => hlim n 2) haz₀ haz₁ (hz 2).1 (hz 2).2
    ((hflow 0).symm.trans_le (h1 _)) hne
  obtain ⟨γ, θ', m₁, m₁', g₁, g₁', y₀, y₁, hg₁, hg₁', hγv, hγθ, hγ, hγr, hγf, hγA, hy₀, hy₁, hγflow,
    h2, hl⟩ := h.exists_isTrajectory ha hF hρ₀ hρ' hM hv'
  have hi₀ := tendsto_nhds_unique_inseparable (tendsto_orbitPoint hJ (hl 2).1) hrun.1
  have hi₁ := tendsto_nhds_unique_inseparable (tendsto_orbitPoint hJ (hl 2).2) hrun.2
  obtain rfl := h.eq_of_inseparable hF ha hy₀ haz₀ hi₀
  obtain rfl := h.eq_of_inseparable hF ha hy₁ haz₁ hi₁
  -- the flow is one
  have h3 : D.flow (gaugeField D.isLocalFrameOn D.field g₁ (x m₁))
      (gaugeField D.isLocalFrameOn D.field g₁' (x m₁')) = 1 := by
    refine le_antisymm ?_ (h2.resolve_left fun h2 => hne ?_)
    · rw [← hγflow, flow_belowTriple_eq hF.exists_phase hi₀ hi₁, ← hflow 0]
      exact h1 _
    · simp only [h2] at hrun
      exact (tendsto_nhds_unique_inseparable hrun.1 tendsto_const_nhds).trans
        (tendsto_nhds_unique_inseparable tendsto_const_nhds hrun.2)
  -- the limit begins at the monopole
  have hk₁ := inv_mem_gaugeGroup hg₁
  have hgs := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg₁ (hxs m₁)
  have hgs' := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hg₁' (hxs m₁')
  have h4 := hγf.gaugeField hu hu0 D.isTame hgs hgs' hk₁
  have h5 := D.functional_gaugeField_sub hgs hgs' hk₁
  have h6 := flow_gaugeField_gaugeField (D := D) hk₁ hgs hgs'
  rw [gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hg₁ (x m₁),
    gaugeField_gaugeField hu0 hk₁ hg₁'] at h4 h5 h6
  refine ⟨_, hφ.comp hκκ, s, _, _, mul_mem_gaugeGroup hg₁' hk₁, h4, by linarith, h6.trans h3,
    TendsToPath.of_mem_gaugeOrbit hu0 (γ := γ) ?_ ⟨g₁, hg₁, funext fun t => ?_⟩⟩
  · have h7 (n : ℕ) := (hx' (φ n) m₁').gaugeField (D.change Q _).isTame hu0 hn (hg (φ n))
    exact (tendsToPerturbation_change hε').tendsToPath_of_tendstoUniformly (e := D.orientedFrame) hu
      hu0 D.isTame hr ⟨M', .of_forall hvM⟩ hF (fun n => isTrajectory_blowUp hu hu0
        (D.change Q _).isTame (hy _) (hx' _ _) (h7 n) ⟨(hx' _ _).isCriticalPoint, rfl⟩
          ⟨(h7 n).isCriticalPoint, rfl⟩) hk hkv hκκ s hγ hγθ hγv hunif hlim'
  · have h7 := gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hk₁ (γ t).blowDown
    simp only [inv_inv] at h7
    rw [← blowUp_gaugeField hu0 hg₁, h7, blowUp_blowDown (hγ.2.1 t) (hγr t).ne']

end FurtherProofs.MonopoleKnot.SliceDatum
