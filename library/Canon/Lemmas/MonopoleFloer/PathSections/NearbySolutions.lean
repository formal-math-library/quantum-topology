/-
Solutions near a trajectory are trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.RegularCharts

/-!
# Solutions near a trajectory

A solution of the equation in Coulomb gauge which is near a trajectory, up to rotations whose angles
change slowly, is a trajectory with the same ends.  It lies off the boundary of the blow-up, or in
it, if the given one does.

## Main result

* `MonopoleFloer.IsCoulombFlow.exists_forall_isTrajectory`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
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
    Completion (FrameFields e.isFrame SpinorPair)}
  (h : IsCoulombFlow hT b lam J s q N)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {ε : P}
  (hN : ∀ c, IsCriticalPoint e.isFrame u (q ε) c → IsNondegenerate e.isFrame u (q ε) c)
  (hrad : ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
    IsSolution b lam (fun t => -N 1 ε (z t)) z → (∀ t, J (z t) ≠ 0) → ∀ t,
      (∃ c > 0, orderRadius hT J 3 (z t) = c * orderRadius hT J 3 (z 0)) ∧
        (s = 1 ∨ orderRadius hT J 3 (z t) = 0))

include h hu hu0 hq hN hrad

/-- **Solutions near a trajectory** are trajectories with the same ends, on the same side of the
boundary of the blow-up. -/
theorem IsCoulombFlow.exists_forall_isTrajectory {a a' : CriticalClass e.isFrame u (q ε)}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u (q ε) a a' γ)
    (hs : s = 1 ∧ (∀ t, 0 < (γ t).radius) ∨ s = 0 ∧ ∀ t, (γ t).radius = 0) {θ : ℝ → Y → ℝ}
    (hθ : IsCoulombGauge e.isFrame u γ θ) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) :
    ∃ r > 0, ∀ z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      IsSolution b lam (fun t => -N 0 ε (z t)) z → (∀ t, J (z t) ≠ 0) →
      (∃ α : ℝ → ℝ, (∀ s t, |α s - α t| ≤ r * |s - t|) ∧
        ∀ t, ‖rotate J (α t) (z t) - hT.embed 2 (v t)‖ ≤ r) →
      ∃ (γ' : ℝ → BlownUp Y) (θ' : ℝ → Y → ℝ) (w : ℝ → FrameFields e.isFrame SpinorPair),
        IsTrajectory e.isFrame u (q ε) a a' γ' ∧
        (s = 1 ∧ (∀ t, 0 < (γ' t).radius) ∨ s = 0 ∧ ∀ t, (γ' t).radius = 0) ∧
        IsCoulombGauge e.isFrame u γ' θ' ∧ IsCoulombPath u γ' θ' w ∧
        ∀ t, hT.embed 2 (w t) = z t := by
  have hJ := h.isCircleAction_phase hu0
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hs' : s = 1 ∨ ∀ t, (γ t).radius = 0 := hs.imp And.left And.right
  obtain ⟨_, _, y, -, hy⟩ := h.exists_isFlowLine_embed_ne_zero hu hu0 hq hγ hs' hθ hv
  replace hy (t : ℝ) : y 1 t = hT.embed 3 (v t) := (hy 1).1 t
  by_contra! h0
  choose z hz hz0 hα h1 using fun i : ℕ => h0 (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose α hα hl using hα
  have hr (r : ℝ) (hr : 0 < r) : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < r :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr
  have hα' (r : ℝ) (h2 : r > 0) : ∀ᶠ i in atTop, ∀ s t, |α i s - α i t| ≤ r * |s - t| :=
    (hr r h2).mono fun i hi s t => (hα i s t).trans (by gcongr)
  -- the solutions are smooth lines near the trajectory in every order
  choose w hw hwz using fun i =>
    h.exists_isSmoothLine hu hu0 (n := 0) (z i).continuous (hz i) (hz0 i)
  have hw0 (i : ℕ) (t : ℝ) : (extendedSection.symm ⇑(w i t)).2.2 ≠ 0 :=
    (h.apply_embed_eq_zero_iff hu0 2 (w i t)).not.1 (by rw [hwz]; exact hz0 i t)
  have h2 (r : ℝ) (h2 : 0 < r) : ∀ᶠ i in atTop, ∀ t,
      ‖rotate J (α i t) (hT.embed 3 (w i t)) - hT.embed 3 (v t)‖ ≤ r := by
    filter_upwards [h.eventually_norm_sub_rotate_lt hu hu0 hq hγ hs' hθ hv hα' (n := 0)
      (fun r h2 => (hr r h2).mono fun i hi t => by rw [hwz]; exact (hl i t).trans hi.le)
      (.of_forall fun i => ⟨hw i, hw0 i⟩) 3 h2] with i hi t
    have h3 := (hi t).le
    rwa [← hJ.norm_rotate (α i t), map_sub, hJ.rotate_rotate_neg] at h3
  obtain ⟨Z, hZ⟩ := Eventually.choice (r := fun i (Z : ℝ →ᵇ _) => ∀ t, Z t = hT.embed 3 (w i t))
    ((h2 1 one_pos).mono fun i hi => ⟨.ofNormedAddCommGroup _
      (hj.continuous_embed (hw i).isSmoothFamily 3) (‖y 1‖ + 1) fun t => by
        rw [← hJ.norm_rotate (α i t)]
        linarith [hi t, norm_le_norm_add_norm_sub' (rotate J (α i t) (hT.embed 3 (w i t)))
          (hT.embed 3 (v t)), hy t ▸ (y 1).norm_coe_le_norm t], fun _ => rfl⟩)
  replace h2 (r : ℝ) (h3 : 0 < r) : ∀ᶠ i in atTop, ∀ t,
      ‖rotate J (α i t) (Z i t) - hT.embed 3 (v t)‖ ≤ r := by
    filter_upwards [hZ, h2 r h3] with i hi h4 t
    rw [hi]
    exact h4 t
  have hZs : ∀ᶠ i in atTop, IsSolution b lam (fun t => -N 1 ε (Z i t)) (Z i) ∧
      ∀ t, J (Z i t) ≠ 0 := hZ.mono fun i hi => by
    simp only [hi, funext hi]
    exact ⟨h.isSolution_of_isSmoothLine hu hu0 (hw i) (hw0 i) 1, fun t =>
      (h.apply_embed_eq_zero_iff hu0 3 (w i t)).not.2 (hw0 i t)⟩
  -- their radii
  have hZr : ∀ᶠ i in atTop, s = 1 ∧ (∀ t, 0 < orderRadius hT J 3 (Z i t)) ∨
      s = 0 ∧ ∀ t, orderRadius hT J 3 (Z i t) = 0 := by
    obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := hs
    · have h5 : 0 < orderRadius hT J 3 (y 1 0) := by
        rw [hy, h.orderRadius_path hu0 hγ.2.1 hv]
        exact h4 0
      obtain ⟨r, h6, h7⟩ := h.exists_norm_orderRadius_sub_le hu0 3 (y 1) (half_pos h5)
      filter_upwards [hZs, h2 r h6] with i hi h8
      refine .inl ⟨h3, fun t => ?_⟩
      obtain ⟨⟨c, hc, h9⟩, -⟩ := hrad (Z i) hi.1 hi.2 t
      rw [h9]
      have h10 := abs_le.1 (h7 (Z i) fun t => ⟨α i t, by rw [hy]; exact h8 t⟩)
      exact mul_pos hc (by linarith)
    · exact hZs.mono fun i hi => .inr ⟨h3, fun t =>
        (hrad (Z i) hi.1 hi.2 t).2.resolve_left (by simp [h3])⟩
  obtain ⟨i, ⟨γ', θ', w', ⟨h3, -⟩, h4, h5, h6⟩, h7, h8⟩ :=
    ((h.eventually_exists_isTrajectory hu hu0 hq hN hγ hs' hθ hv (z := Z) (α := α)
      ((hZs.and hZr).mono fun i hi => ⟨hi.1.1, fun t => ⟨hi.1.2 t, hi.2.elim (fun h => (h.2 t).le)
        fun h => (h.2 t).ge, hi.2.imp And.left fun h => h.2 t⟩⟩) fun r h3 =>
          (hα' r h3).and (h2 r h3)).and (hZ.and hZr)).exists
  have h9 (t : ℝ) : orderRadius hT J 3 (Z i t) = (γ' t).radius := by
    rw [← h6, h.orderRadius_path hu0 h3.2.1 h5]
  simp only [h9] at h8
  obtain ⟨t, ht⟩ := h1 i γ' θ' w' h3 h8 h4 h5
  refine ht ?_
  rw [← hwz, hT.embed_injective 3 ((h6 t).trans (h7 t))]

end MonopoleFloer
