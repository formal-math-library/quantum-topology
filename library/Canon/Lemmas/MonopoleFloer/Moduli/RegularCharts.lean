/-
The moduli space of trajectories near a regular one.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Charts
import Canon.Lemmas.MonopoleFloer.Moduli.Kernel
import Canon.Lemmas.MonopoleFloer.Moduli.RadialKernel
import Canon.Lemmas.MonopoleFloer.Moduli.SolutionRadii
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges
import Canon.Lemmas.Topology.HalfSpaceCharts

/-!
# The moduli space near a regular trajectory

Near a regular trajectory the moduli space is an open copy of a vector space of its dimension, or of
a half-space at the boundary of the blow-up.

## Main result

* `MonopoleFloer.exists_isOpenEmbedding_of_isRegularWithin`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Metric Set Manifold
open Module (finrank)
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (contMDiff_direction direction)
open SemilinearFlow (IsFlowLine IsLinearSolution IsRotationChart rotate)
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

omit [T2Space Y] in
/-- The radius at time zero is continuous, and it does not see rotations. -/
theorem IsCoulombFlow.exists_norm_orderRadius_sub_le (h : IsCoulombFlow hT b lam J s q N)
    (hu0 : ∀ x, u x ≠ 0) (n : ℕ) (z : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)) {r : ℝ}
    (hr : 0 < r) : ∃ s > 0, ∀ w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair),
      (∀ t, ∃ α, ‖rotate J α (w t) - z t‖ ≤ s) →
        ‖orderRadius hT J n (w 0) - orderRadius hT J n (z 0)‖ ≤ r := by
  have h1 : Continuous (orderRadius hT J n) :=
    (J.continuous.comp (hT.inclusion ^ n).continuous).norm.sub continuous_const
  obtain ⟨s, hs, h2⟩ := Metric.continuous_iff.1 h1 (z 0) r hr
  refine ⟨s / 2, half_pos hs, fun w hw => ?_⟩
  obtain ⟨α, hα⟩ := hw 0
  have h3 := h2 (rotate J α (w 0)) ((dist_eq_norm _ _).trans_lt (hα.trans_lt (half_lt_self hs)))
  rw [h.orderRadius_rotate hu0, dist_eq_norm] at h3
  exact h3.le

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **The moduli space near a regular trajectory** is an open copy of `ℝⁿ`, or of a half-space at
the boundary of the blow-up. -/
theorem exists_isOpenEmbedding_of_isRegularWithin {q : Field Y → Field Y}
    (hq : IsTame e.isFrame u q)
    (hN : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    {a a' : CriticalClass e.isFrame u q} {S : Set (ℝ → BlownUp Y)} {s : ℝ}
    (hS : ∀ γ', γ' ∈ S ↔ IsTrajectory e.isFrame u q a a' γ' ∧ (s = 1 ∨ ∀ t, (γ' t).radius = 0))
    (γ : S) {T : Set (ℝ → Tangent Y)} (hs : s = 1 ∧ T = univ ∨
      s = 0 ∧ (∀ t, (γ.1 t).radius = 0) ∧ T = boundaryVariations)
    (hr : IsRegularWithin e.isFrame u q T γ) {n : ℕ}
    (hd : HasDimensionWithin e.isFrame u q T γ n) (hab : s = 0 ∨ 0 < (γ.1 0).radius ∨
      a ∈ unstableClasses e.isFrame u q ∧ a' ∈ stableClasses e.isFrame u q) :
    ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Φ : {x // 0 ≤ L x} → ModuliSpace e.isFrame u S),
      Topology.IsOpenEmbedding Φ ∧ (s = 0 ∨ 0 < (γ.1 0).radius → L = 0) ∧
        ∀ x, x.1 = 0 → Φ x = .mk e.isFrame u γ := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨hγ, hγs⟩ := (hS γ).1 γ.2
  obtain ⟨ι, b, lam, J, N, h, hrad⟩ :=
    exists_isCoulombFlow_radius hu hu0 (hT := hT) hq (hs.imp And.left And.left)
  obtain ⟨θ, hθ⟩ := hγ.exists_isCoulombGauge hu hu0
  obtain ⟨v, -, -, -, -, hv, -⟩ := hθ.exists_isCoulombPath hu hu0 hq hγ (hT := hT)
  obtain ⟨x, x', yy, hx, hyy⟩ :=
    h.exists_isFlowLine_embed_ne_zero hu hu0 (fun _ => hq) hγ (ε := 0) hγs hθ hv
  obtain ⟨hon, K, hKf, hKn, hK, hKJ⟩ := h.exists_finrank_eq hu hu0 (fun _ => hq) (ε := 0)
    (fun c hc => hN c (hc.elim (fun h => h.1) fun h => h.1)) hγ hs hr hv hθ 1
    (fun t => ((hyy 1).1 t).symm) hd
  -- the radius at time zero
  have hf : HasStrictFDerivAt (fun z : ℝ →ᵇ _ => orderRadius hT J 3 (z 0))
      (fderiv ℝ (orderRadius hT J 3) (yy 1 0) ∘L BoundedContinuousFunction.evalCLM ℝ 0) (yy 1) := by
    refine HasStrictFDerivAt.comp (f := BoundedContinuousFunction.evalCLM ℝ 0) (yy 1) ?_
      (ContinuousLinearMap.hasStrictFDerivAt _)
    exact (((contDiffOn_orderSpinor h.exists_phase 3).fst.contDiffAt
      ((h.isScaleField 0).isOpen.mem_nhds ((hyy 1).1 0 ▸
        h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 3 0))).hasStrictFDerivAt (by simp))
  obtain ⟨ρ, hρ, Z, hZ, hZ0, hZf⟩ := h.exists_isRotationChart hu hu0 (fun _ => hq) hγ hγs hθ hv
    (ε := 0) (hyy 1).1 hK hKJ hon hf fun z r hr => h.exists_norm_orderRadius_sub_le hu0 3 z hr
  have hγ0 : orderRadius hT J 3 (yy 1 0) = (γ.1 0).radius := by
    rw [(hyy 1).1, h.orderRadius_path hu0 hγ.2.1 hv]
  -- the chart, if the radii are not negative exactly on a half-space
  have key {ρ' : ℝ} (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) {L : K →L[ℝ] ℝ}
      (hL : ∀ x ∈ ball 0 ρ', 0 ≤ L x ↔ 0 ≤ orderRadius hT J 3 (Z x 0))
      (hL0 : s = 0 ∨ 0 < (γ.1 0).radius → L = 0) : ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (Φ : {x // 0 ≤ L x} → ModuliSpace e.isFrame u S), Topology.IsOpenEmbedding Φ ∧
          (s = 0 ∨ 0 < (γ.1 0).radius → L = 0) ∧ ∀ x, x.1 = 0 → Φ x = .mk e.isFrame u γ := by
    obtain ⟨ρ₁, hρ₁, Φ, hΦ, hΦ0⟩ := h.exists_isOpenEmbedding_moduliSpace hu hu0 (fun _ => hq)
      (ε := 0) hN hS γ hθ hv hρ' (hZ.mono hle) (fun t => by rw [hZ0, (hyy 1).1])
      (C := {x | 0 ≤ L x}) fun x hx => (hL x hx).trans ⟨fun h0 t => by
        obtain ⟨⟨c, hc, h1⟩, h2⟩ := hrad (Z x) (hZ.isSolution (ball_subset_ball hle hx))
          (hZ.mem (ball_subset_ball hle hx)) t
        exact ⟨h1 ▸ mul_nonneg hc.le h0, h2⟩, fun h0 => (h0 0).1⟩
    obtain ⟨L', Ψ, hΨ, hL', hΨ0⟩ := HalfSpaceCharts.exists_halfSpaceChart hρ₁ hKn hΦ
    exact ⟨L', Ψ, hΨ, fun h0 => hL' (hL0 h0), fun x hx =>
      (hΨ0 x ⟨0, mem_ball_self hρ₁, (map_zero L).ge⟩ hx rfl).trans (hΦ0 _ rfl)⟩
  by_cases h0 : 0 < (γ.1 0).radius
  · obtain ⟨ρ', hρ', hle, h1⟩ := hZ.exists_forall_pos hρ (f := fun z => orderRadius hT J 3 (z 0))
      (fun r hr => h.exists_norm_orderRadius_sub_le hu0 3 (Z 0) hr) (by rwa [hZ0, hγ0])
    exact key hρ' hle (L := 0) (fun x hx => iff_of_true le_rfl (h1 x hx).le) fun _ => rfl
  by_cases h1 : s = 0
  · exact key hρ le_rfl (L := 0) (fun x hx => iff_of_true le_rfl
      ((hrad (Z x) (hZ.isSolution hx) (hZ.mem hx) 0).2.resolve_left (by simp [h1])).ge)
        fun _ => rfl
  have h2 (t : ℝ) : (γ.1 t).radius = 0 := by
    by_contra h2
    exact h0 (hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' h2) 0)
  obtain ⟨ha, ha'⟩ := (hab.resolve_left h1).resolve_left h0
  obtain ⟨w, hw, hw0⟩ := h.exists_fderiv_orderRadius_ne_zero hu hu0 (fun _ => hq) (ε := 0)
    (fun c hc => hN c (hc.elim (fun h => h.1) fun h => h.1)) ha ha' hγ h2
    (hs.elim And.left fun h => absurd h.1 h1) hv hθ 1 fun t => ((hyy 1).1 t).symm
  exact key hρ le_rfl (L := (fderiv ℝ (orderRadius hT J 3) (yy 1 0) ∘L
    BoundedContinuousFunction.evalCLM ℝ 0) ∘L K.subtypeL) (fun x hx =>
      have h4 := (hZf ⟨⟨w, (hK w).2 hw⟩, hw0⟩ x hx).trans (add_eq_right.2 (hγ0.trans (h2 0)))
      ⟨fun h => h.trans_eq h4.symm, fun h => h.trans_eq h4⟩) fun h => absurd h (not_or.2 ⟨h1, h0⟩)

end MonopoleFloer
