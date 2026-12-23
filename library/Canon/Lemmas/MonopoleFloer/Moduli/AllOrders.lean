/-
Lines near a trajectory in one order are near it in every order.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.UniformLifts
import Canon.Lemmas.MonopoleFloer.Push.GaugeLines
import Canon.Lemmas.MonopoleFloer.Push.NearbyLines

/-!
# Lines near a trajectory

Let lines in Coulomb gauge tend to the one of a trajectory, in one order of the scale of Hilbert
spaces, uniformly in the time and up to rotations whose angles change slowly.  Then they tend to it
in every order.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_isFlowLine_embed_ne_zero`: flow lines of trajectories.
* `MonopoleFloer.IsCoulombFlow.eventually_norm_sub_rotate_lt`
* `MonopoleFloer.IsCoulombFlow.tendsToPath`: trajectories in Coulomb gauge.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsFlowLine rotate)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

variable (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P} {a a' : CriticalClass e.isFrame u (q ε)}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ)
  (hs : s = 1 ∨ ∀ t, (γ t).radius = 0) {θ : ℝ → Y → ℝ} (hθ : IsCoulombGauge e.isFrame u γ θ)
  {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)

include h hu hu0 hq hγ hs hθ hv

/-- Trajectories in a given Coulomb gauge are flow lines in every order, and the circle acts freely
at their ends. -/
theorem IsCoulombFlow.exists_isFlowLine_embed_ne_zero :
    ∃ (x x' : FrameFields e.isFrame SpinorPair)
      (y : ℕ → ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)),
      (∀ n, J (hT.embed n x) ≠ 0 ∧ J (hT.embed n x') ≠ 0) ∧
      ∀ n, (∀ t, y n t = hT.embed (n + 2) (v t)) ∧
        IsFlowLine b lam (N n ε) (hT.embed (n + 2) x) (hT.embed (n + 2) x') (y n) := by
  obtain ⟨c, c', x, x', y, hc, hc', hx, hx', hy⟩ :=
    h.exists_isFlowLine_embed hu hu0 (hq ε) hγ hs hθ hv
  have hJ0 {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {x : FrameFields e.isFrame SpinorPair}
      (hx : ⇑x = extendedSection (0, c.toPair)) (n : ℕ) : J (hT.embed n x) ≠ 0 := by
    refine (h.apply_embed_eq_zero_iff hu0 n x).not.2 ?_
    rw [hx, LinearEquiv.symm_apply_apply]
    exact smul_ne_zero (by linarith [hc.2.1]) (spinor_ne_zero hc)
  exact ⟨x, x', y, fun n => ⟨hJ0 hc.1.1 hx n, hJ0 hc'.1.1 hx' n⟩, hy⟩

variable {w : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {α : ℕ → ℝ → ℝ}
  (hα : ∀ r > 0, ∀ᶠ i in atTop, ∀ s t, |α i s - α i t| ≤ r * |s - t|) {n : ℕ}
  (hl : ∀ r > 0, ∀ᶠ i in atTop, ∀ t,
    ‖rotate J (α i t) (hT.embed (n + 2) (w i t)) - hT.embed (n + 2) (v t)‖ ≤ r)

include hα hl

/-- **Lines near a trajectory in one order** are near it in every order. -/
theorem IsCoulombFlow.eventually_norm_sub_rotate_lt (hw : ∀ᶠ i in atTop,
      IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ (w i) ∧
        ∀ t, (extendedSection.symm ⇑(w i t)).2.2 ≠ 0) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ t, ‖hT.embed m (w i t) - rotate J (-α i t) (hT.embed m (v t))‖ < r := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  have hsc := h.isScaleField ε
  obtain ⟨x, x', y, hJ0, hy⟩ := h.exists_isFlowLine_embed_ne_zero hu hu0 hq hγ hs hθ hv
  obtain ⟨σ, c₀, hc₀, hR, hσ⟩ := SemilinearFlow.exists_inner_inclusion_basis (hT := hT)
    h.exists_eigenvector
  have key (k : ℕ) : ∀ r > 0, ∀ᶠ i in atTop, ∀ t,
      ‖rotate J (α i t) (hT.embed (n + k + 2) (w i t)) - hT.embed (n + k + 2) (v t)‖ ≤ r := by
    induction k with
    | zero => exact hl
    | succ k ih =>
      intro r hr
      have hi (v : FrameFields e.isFrame SpinorPair) :
          hT.inclusion (hT.embed (n + (k + 1) + 2) v) = hT.embed (n + k + 2) v :=
        hT.inclusion_embed (n + k + 2) v
      have h1 := (hy (n + (k + 1))).2
      have h2 := (hy (n + k)).2
      simp only [funext (hy _).1] at h1 h2
      refine hJ.eventually_norm_rotate_sub_le h.exists_finset hR hc₀ hσ (fun x => ?_) hsc.isOpen
        (hsc.contDiffOn (n + k)) (fun α x hx => ⟨h.apply_rotate_ne_zero hu0 α hx,
          (h.isCircleAction hu hu0 hq).2.1 (n + k) ε α x hx⟩) h1.continuous h1.tendsto_atBot
        h1.tendsto_atTop (fun t => ?_) ?_ ?_ ?_ (hw.mono fun i hi' => ?_) hα (by simpa only [hi]) hr
      · have h3 := phase_inclusion_pow h.exists_phase 1 x
        rw [pow_one] at h3
        exact h3.symm
      · rw [hi]
        exact h.apply_embed_path_ne_zero hu0 hγ.2.1 hv (n + k + 2) t
      · rw [hi]
        exact (hJ0 _).1
      · rw [hi]
        exact (hJ0 _).2
      · simpa only [hi] using h2.isSolution
      · simp only [hi]
        exact ⟨hj.continuous_embed hi'.1.isSmoothFamily _, fun t =>
          (h.apply_embed_eq_zero_iff hu0 _ _).not.2 (hi'.2 t),
            h.isSolution_of_isSmoothLine hu hu0 hi'.1 hi'.2 (n + k)⟩
  obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le (n + m + 2)
  filter_upwards [key m (r / (2 * C)) (by positivity)] with i hi t
  refine (hC' (v t) (w i t) (-α i t) m (by omega)).trans_lt ?_
  rw [← hJ.norm_rotate (α i t), map_sub, hJ.rotate_rotate_neg]
  refine (mul_le_mul_of_nonneg_left (hi t) hC.le).trans_lt ?_
  have h1 : C * (r / (2 * C)) = r / 2 := by field_simp
  linarith

/-- **Trajectories near a given one** in one order tend to it. -/
theorem IsCoulombFlow.tendsToPath {γ' : ℕ → ℝ → BlownUp Y} {θ' : ℕ → ℝ → Y → ℝ}
    (hγ' : ∀ᶠ i in atTop, (∃ a b : CriticalClass e.isFrame u (q ε),
      IsTrajectory e.isFrame u (q ε) a b (γ' i)) ∧ (s = 1 ∨ ∀ t, (γ' i t).radius = 0) ∧
        IsCoulombGauge e.isFrame u (γ' i) (θ' i) ∧ IsCoulombPath u (γ' i) (θ' i) (w i)) :
    TendsToPath e.isFrame u γ' γ := by
  refine tendsToPath_of_embed hu hu0 h (hq ε) hγ hθ hv (g' := fun _ _ => 1) (θ' := θ') (v' := w)
    (hγ'.mono fun i ⟨⟨a, b, h1⟩, _, h2, h3⟩ => ?_) fun m r hr => ?_
  · simp only [BlownUp.gauge_one]
    exact ⟨h1.2.1, const_mem_gaugeGroup norm_one, h2, h3⟩
  · filter_upwards [h.eventually_norm_sub_rotate_lt hu hu0 hq hγ hs hθ hv hα hl (hγ'.mono
      fun i ⟨⟨a, b, h1⟩, h2, h3, h4⟩ => ⟨h3.isSmoothLine hu hu0 (hq ε) h1 h2 h4,
        h4.spinor_ne_zero hn hu0 h1.2.1⟩) m hr] with i hi t
    exact ⟨_, hi t⟩

end MonopoleFloer
