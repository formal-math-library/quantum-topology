/-
Trajectories of the blown-up gradient that are cut out by sections persist.
-/
import Canon.Lemmas.MonopoleFloer.Push.CutLines
import Canon.Lemmas.MonopoleFloer.Push.PersistentTrajectories
import Canon.Lemmas.MonopoleFloer.Sections.Extension

/-!
# Trajectories that are cut out by sections persist

A regular trajectory in dimension two, where a section of the line bundle of a basepoint has a
transverse zero at time zero, is singled out by this zero.  So if other terms replace those of its
equation and other sections replace the section, there are trajectories of the new equations with
zeros of the new sections which tend to it, and all of them agree in the end up to gauge
transformations.

## Main results

* `MonopoleFloer.exists_tendsToPath_of_cut`: **existence**.
* `MonopoleFloer.eventually_mem_gaugeOrbit_of_cut`: **uniqueness**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine ReplacesTerm SinglesOut rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {q' : ℕ → Field Y → Field Y}
  (hq' : ∀ i, IsTame e.isFrame u (q' i))
  {W : ℕ → ℕ → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} {R : ℕ → (ℝ → ℝ) → Prop}
  {a a' : CriticalClass e.isFrame u (q ε)} (hc : ∀ c, a.IsRepresentedBy e.isFrame u (q ε) c ∨
    a'.IsRepresentedBy e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) {T : Set (ℝ → Tangent Y)}
  (hs : s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations)
  (hr : IsRegularWithin e.isFrame u (q ε) T γ) {θ : ℝ → Y → ℝ}
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
  (hθ : IsCoulombGauge e.isFrame u γ θ) {x x' : FrameFields e.isFrame SpinorPair}
  (hx : (extendedSection.symm ⇑x).2.2 ≠ 0) (hx' : (extendedSection.symm ⇑x').2.2 ≠ 0)
  {y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
  (hy : ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
    IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n))
  (hd : HasDimensionWithin e.isFrame u (q ε) T γ 2) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F] {p : Y} {S : F → BlownUp Y → ℂ}
  (hS : IsSectionFamily e.isFrame u p S) (h0 : S 0 (γ 0) = 0)
  (ht : IsTransverseAt e.isFrame u (q ε) (S 0) T γ) {κ : ℕ → F} (hκ : Tendsto κ atTop (𝓝 0))

include h hu hu0 hq hc hγ hs hr hv hθ hy hd hS h0 ht hκ

/-- The zeros of the sections single out the trajectory. -/
private theorem exists_singlesOut : ∃ n₀, ∀ n, n₀ ≤ n →
    ∃ (κ' : ℕ → (ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) → ℂ) (ℓ : _),
      SinglesOut b lam J (N n ε) (y n) atTop κ' ℓ ∧ ∃ δ > 0, ∀ᶠ i in atTop,
        ∀ (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair))
          (w : FrameFields e.isFrame SpinorPair), z 0 = hT.embed (n + 2) w →
          (∃ α, ‖rotate J α (z 0) - y n 0‖ ≤ δ) →
          (κ' i z = 0 ↔ S (κ i) (pairPoint e.toFun (extendedSection.symm ⇑w).2) = 0) := by
  have hJ := h.isCircleAction_phase hu0
  have hv0 := hv.spinor_ne_zero hn hu0 hγ.2.1 0
  obtain ⟨n₀, hn₀⟩ := hS.exists_extension hu hu0 h.exists_phase hJ hv0
  refine ⟨n₀, fun n hn' => ?_⟩
  obtain ⟨L, S', hL, hSJ, ⟨r, hr0, hS'⟩, hSL⟩ := hn₀ n hn'
  have hy0 := (hy n).1 0
  have h1 := hS.tendsto_embed hu hu0 (hT := hT) hv0 hκ (v := fun _ => v 0)
    fun _ => tendsto_const_nhds
  rw [hv.pairPoint_eq hn hu0 hγ.2.1 0, (hS.isBasepointSection 0).apply_gauge (hv.mem_gaugeGroup 0)
    (hγ.2.1 0).1, h0, mul_zero, ← hv.pairPoint_eq hn hu0 hγ.2.1 0] at h1
  have h2 := hκ.norm.eventually_lt_const (norm_zero.trans_lt hr0)
  refine ⟨fun i z => S' (κ i) (z 0), _, .of_family (L := L) (by simpa only [hy0] using hSL) hSJ hκ
    (h1.congr' (h2.mono fun i hi => ?_)) (h.existsUnique_isLinearSolution hu hu0 hq hc hγ hs hr hv
      hθ n (fun t => ((hy n).1 t).symm) hd (hS.isBasepointSection 0) h0 ht hL), r / 2, half_pos hr0,
        h2.mono fun i hi z w hz ⟨α, hα⟩ => ?_⟩
  · rw [hy0]
    exact (hS' _ _ hi (by simpa using hr0)).symm
  · obtain ⟨w', hw', hSw'⟩ := hS.exists_rotate hu0 h.exists_phase (hT := hT) α w
    have h3 := hS' _ w' hi (by
      rw [hw', ← hz, ← hy0]
      exact hα.trans_lt (half_lt_self hr0))
    rw [hw', ← hz, hSw'] at h3
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rw [hSJ _ α _ h4] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left (Complex.exp_ne_zero _)
    · rw [h4, mul_zero] at h3
      simpa only [hJ.rotate_neg_rotate] using hSJ _ (-α) _ h3

include hq' hx hx'

/-- **Trajectories that are cut out by sections persist.** -/
theorem exists_tendsToPath_of_cut
    (hW : ∀ i, IsCoulombFlow hT b lam J 1 (fun _ : ℝ => q' i) fun n _ => W n i)
    (hc' : ∀ i c, IsCriticalPoint e.isFrame u (q' i) c → IsNondegenerate e.isFrame u (q' i) c)
    (hR : ∀ i ρ, R i ρ → ∀ t, 0 ≤ ρ t)
    (hM : ∀ n, ∃ r M, ReplacesTerm b lam J (N n ε) (y n) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M) :
    ∃ γ' : ℕ → ℝ → BlownUp Y, TendsToPath e.isFrame u γ' γ ∧ ∀ᶠ i in atTop,
      (R i fun t => (γ' i t).radius) ∧ S (κ i) (γ' i 0) = 0 ∧
        ∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i) := by
  obtain ⟨n₀, h1⟩ := exists_singlesOut h hu hu0 hq hc hγ hs hr hv hθ hy hd hS h0 ht hκ
  obtain ⟨γ', θ', w, h2, h3⟩ := exists_tendsToPath_of_replacesTerm h hu hu0 hq hq' hγ hθ hv hx hx'
    hW hy hc' hR hM (V := ℂ) (K := fun i w =>
      S (κ i) (pairPoint e.toFun (extendedSection.symm ⇑(w 0)).2) = 0) (n₀ := n₀) fun n hn' => by
    obtain ⟨κ', ℓ, h2, δ, hδ, h3⟩ := h1 n hn'
    exact ⟨κ', ℓ, h2, δ, hδ, h3.mono fun i hi z w hzw hz => (hi z (w 0) (hzw 0).symm (hz 0)).1⟩
  refine ⟨γ', h2, h3.mono fun i ⟨h4, h5, h6, a, b, h7⟩ => ⟨h4, ?_, a, b, h7⟩⟩
  rw [h6.pairPoint_eq hn hu0 h7.2.1, (hS.isBasepointSection _).apply_gauge (h6.mem_gaugeGroup 0)
    (h7.2.1 0).1] at h5
  exact (mul_eq_zero.1 h5).resolve_left (norm_ne_zero_iff.1
    (((h6.mem_gaugeGroup 0).2 p).trans_ne one_ne_zero))

/-- **Trajectories near one that is cut out** are unique. -/
theorem eventually_mem_gaugeOrbit_of_cut {s' : ℝ}
    (hW : ∀ i, IsCoulombFlow hT b lam J s' (fun _ : ℝ => q' i) fun n _ => W n i)
    (hM : ∀ n, ∃ r M, ReplacesTerm b lam J (N n ε) (y n) atTop (W n)
      (fun i z => R i fun t => orderRadius hT J (n + 2) (z t)) r M)
    {γ' : Fin 2 → ℕ → ℝ → BlownUp Y} (hlim : ∀ j, TendsToPath e.isFrame u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q' i),
      IsTrajectory e.isFrame u (q' i) a b (γ' j i)) ∧ (s' = 1 ∨ ∀ t, (γ' j i t).radius = 0))
    (hR : ∀ j, ∀ᶠ i in atTop, (R i fun t => (γ' j i t).radius) ∧ S (κ i) (γ' j i 0) = 0) :
    ∀ᶠ i in atTop, γ' 1 i ∈ gaugeOrbit (e := e.toFun) e.isFrame u (γ' 0 i) := by
  obtain ⟨n₀, h1⟩ := exists_singlesOut h hu hu0 hq hc hγ hs hr hv hθ hy hd hS h0 ht hκ
  obtain ⟨κ', ℓ, h2, δ, hδ, h3⟩ := h1 n₀ le_rfl
  obtain ⟨r, M, hM⟩ := hM n₀
  have hJ := h.isCircleAction_phase hu0
  have h4 := eventually_exists_mem_gaugeOrbit h hu hu0 hq hq' hW hγ hθ hv hx hx' (hy n₀).1 (hy n₀).2
    hM h2 hlim hγ' (S := {0}) fun j w hw hwy δ' hδ' => by
    filter_upwards [hw, hR j, hwy δ hδ, h3, hγ' j]
      with i ⟨h4, h5⟩ ⟨h6, h7⟩ h8 h9 ⟨⟨a, b, h10⟩, _⟩
    refine ⟨0, rfl, fun t => by simpa using hδ'.le, by simpa only [add_zero], fun z hz => ?_⟩
    have hz0 := hz 0
    rw [add_zero] at hz0
    obtain ⟨α, hα⟩ := h8 0
    refine (h9 z (w i 0) hz0 ⟨-α, ?_⟩).2 ?_
    · rw [← hJ.norm_rotate α, map_sub, hJ.rotate_rotate_neg, hz0]
      exact hα.le
    · obtain ⟨g, hg, h11⟩ := h5 0
      rw [h11, (hS.isBasepointSection _).apply_gauge hg (h10.2.1 0).1, h7, mul_zero]
  filter_upwards [h4] with i ⟨τ, hτ, τ', hτ', h5⟩
  obtain rfl : τ = 0 := hτ
  obtain rfl : τ' = 0 := hτ'
  simpa using h5

end MonopoleFloer
