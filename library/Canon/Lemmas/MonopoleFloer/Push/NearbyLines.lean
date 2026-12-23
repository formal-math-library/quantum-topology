/-
Lines near a trajectory of the blown-up gradient.
-/
import Canon.Lemmas.MonopoleFloer.Limits.BoundedTrajectories
import Canon.Lemmas.MonopoleFloer.Push.TripleLimits

/-!
# Lines near a trajectory

Let perturbations be given whose critical points are not degenerate.  If their equations have lines
on the blow-up which are as near to one trajectory as one likes, in every order of the scale of
Hilbert spaces and up to constant gauge transformations, then there are trajectories which tend to
it.

## Main results

* `MonopoleFloer.IsCoulombFlow.exists_embed_eq_rotate`,
  `MonopoleFloer.IsCoulombFlow.exists_norm_sub_rotate_le`: rotations of triples.
* `MonopoleFloer.exists_tendsToPath_of_forall`: **lines near a trajectory** give trajectories which
  tend to it.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Metric Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- Members of sets which get smaller, chosen one after the other. -/
theorem exists_forall_eventually {X : Type*} [Nonempty X] {A : ℕ → ℕ → X → Prop}
    (hA : ∀ {m m' i x}, m ≤ m' → A m' i x → A m i x) (h : ∀ m, ∀ᶠ i in atTop, ∃ x, A m i x) :
    ∃ x : ℕ → X, ∀ m, ∀ᶠ i in atTop, A m i (x i) := by
  classical
  have h1 (i : ℕ) : ∃ x, ∀ m ≤ i, (∃ x, A m i x) → A m i x := by
    by_cases h2 : ∃ m ≤ i, ∃ x, A m i x
    · obtain ⟨m, hm, hx⟩ := h2
      obtain ⟨x, h3⟩ := Nat.findGreatest_spec (P := fun m => ∃ x, A m i x) hm hx
      exact ⟨x, fun m hm hx => hA (Nat.le_findGreatest hm hx) h3⟩
    · exact ⟨Classical.arbitrary X, fun m hm hx => (h2 ⟨m, hm, hx⟩).elim⟩
  choose x hx using h1
  exact ⟨x, fun m => by filter_upwards [h m, eventually_ge_atTop m] with i h2 h3 using hx i m h3 h2⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y]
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

omit [T2Space Y] [ConnectedSpace Y] in
/-- The rotations of a triple are triples. -/
theorem IsCoulombFlow.exists_embed_eq_rotate (h : IsCoulombFlow hT b lam J s q N) (α : ℝ)
    (v : FrameFields e.isFrame SpinorPair) :
    ∃ w : FrameFields e.isFrame SpinorPair, ∀ m, hT.embed m w = rotate J α (hT.embed m v) := by
  choose R hR hJR using h.exists_phase
  exact ⟨v + Real.sin α • R v + (1 - Real.cos α) • R (R v), fun m => by
    simp only [SemilinearFlow.rotate_apply, hJR, map_add, map_smul]⟩

omit [T2Space Y] [ConnectedSpace Y] in
/-- Triples which are near up to rotations in one order are near in the lower orders. -/
theorem IsCoulombFlow.exists_norm_sub_rotate_le (h : IsCoulombFlow hT b lam J s q N) (m : ℕ) :
    ∃ C > 0, ∀ (v w : FrameFields e.isFrame SpinorPair) (α : ℝ), ∀ j ≤ m,
      ‖hT.embed j w - rotate J α (hT.embed j v)‖ ≤
        C * ‖hT.embed m w - rotate J α (hT.embed m v)‖ := by
  refine ⟨1 + ∑ k ∈ Finset.range (m + 1), ‖hT.inclusion ^ k‖, by positivity, fun v w α j hj => ?_⟩
  obtain ⟨v', hv'⟩ := h.exists_embed_eq_rotate α v
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← hv', ← hv', ← map_sub, ← map_sub, ← hT.inclusion_pow_embed j k]
  refine ((hT.inclusion ^ k).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 := Finset.single_le_sum (f := fun k => ‖hT.inclusion ^ k‖)
    (fun k _ => norm_nonneg (hT.inclusion ^ k)) (Finset.mem_range.2 (by omega : k < j + k + 1))
  linarith

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

variable {p : Field Y → Field Y} (hp : IsTame e.isFrame u p) {a a' : CriticalClass e.isFrame u p}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u p a a' γ)
  {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}

include hp hγ

/-- **Lines near a trajectory** are trajectories that tend to it. -/
theorem exists_tendsToPath_of_forall (h : IsCoulombFlow hT b lam J s q N)
    (hθ : IsCoulombGauge e.isFrame u γ θ) (hv : IsCoulombPath u γ θ v)
    {q' : ℕ → Field Y → Field Y} (hq' : ∀ i, IsTame e.isFrame u (q' i))
    (hc : ∀ i c, IsCriticalPoint e.isFrame u (q' i) c → IsNondegenerate e.isFrame u (q' i) c)
    {R : ℕ → (ℝ → FrameFields e.isFrame SpinorPair) → Prop}
    (hR : ∀ m r, 0 < r → ∀ᶠ i in atTop, ∃ w : ℝ → FrameFields e.isFrame SpinorPair,
      IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' i)) univ w ∧
      (∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius) ∧ R i w ∧
      ∀ t, ∃ α, ‖hT.embed m (w t) - rotate J α (hT.embed m (v t))‖ ≤ r) :
    ∃ (γ' : ℕ → ℝ → BlownUp Y) (θ' : ℕ → ℝ → Y → ℝ)
      (w : ℕ → ℝ → FrameFields e.isFrame SpinorPair), TendsToPath e.isFrame u γ' γ ∧
        ∀ᶠ i in atTop, R i (w i) ∧
          (∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i)) ∧
          IsCoulombGauge e.isFrame u (γ' i) (θ' i) ∧ IsCoulombPath u (γ' i) (θ' i) (w i) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hJ := h.isCircleAction_phase hu0
  obtain ⟨w, hw⟩ := exists_forall_eventually
    (A := fun m i (w : ℝ → FrameFields e.isFrame SpinorPair) =>
      (IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' i)) univ w ∧
        (∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w t)).2).radius) ∧ R i w) ∧
      ∀ t, ∃ α, ∀ j ≤ m, ‖hT.embed j (w t) - rotate J α (hT.embed j (v t))‖ ≤ 1 / ((m : ℝ) + 1))
    (fun {m m' i x} hm hx => ⟨hx.1, fun t => (hx.2 t).imp fun α hα j hj =>
      (hα j (hj.trans hm)).trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩)
      fun m => by
    obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le m
    filter_upwards [hR m (1 / ((m : ℝ) + 1) / C) (by positivity)] with i ⟨w, h1, h2, h3, h4⟩
    exact ⟨w, ⟨h1, h2, h3⟩, fun t => (h4 t).imp fun α hα j hj => (hC' _ _ α j hj).trans
      ((mul_le_mul_of_nonneg_left hα hC.le).trans_eq (mul_div_cancel₀ _ hC.ne'))⟩
  obtain ⟨v₁, -, -, x, x', hv₁, -, -, -, -, hl⟩ := hθ.exists_isCoulombPath hu hu0 hp hγ (hT := hT)
  obtain rfl : v₁ = v := funext fun t =>
    FarTopology.InstantonClosed.FrameFields.ext' ((hv₁.coe_eq t).trans (hv.coe_eq t).symm)
  obtain ⟨B, hB⟩ := FarTopology.InstantonClosed.Cylinder.exists_norm_le_of_tendsto
    (hj.continuous_embed (hv.isSmoothFamily hu hu0 hγ.1) 3) (hl 3).2 (hl 3).1
  have h1 (i : ℕ) : ∃ (γ' : ℝ → BlownUp Y) (θ' : ℝ → Y → ℝ),
      (IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' i)) univ (w i) ∧
        ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w i t)).2).radius) →
      (∀ t, ∃ α, ‖hT.embed 3 (w i t) - rotate J α (hT.embed 3 (v₁ t))‖ ≤ 1) →
      (∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b γ') ∧
        IsCoulombGauge e.isFrame u γ' θ' ∧ IsCoulombPath u γ' θ' (w i) := by
    by_cases h2 : (IsSmoothLine (fun _ => coulombField e.isFrame u 1 (q' i)) univ (w i) ∧
      ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(w i t)).2).radius) ∧
      ∀ t, ∃ α, ‖hT.embed 3 (w i t) - rotate J α (hT.embed 3 (v₁ t))‖ ≤ 1
    · obtain ⟨a, b, γ', θ', h3, h4, h5⟩ := h2.1.1.exists_isTrajectory hu hu0 (hT := hT) (hq' i)
        (hc i) h2.1.2 (C := 1 + B) fun t => by
          obtain ⟨α, hα⟩ := h2.2 t
          have h6 := norm_add_le (hT.embed 3 (w i t) - rotate J α (hT.embed 3 (v₁ t)))
            (rotate J α (hT.embed 3 (v₁ t)))
          rw [sub_add_cancel, hJ.norm_rotate] at h6
          linarith [hB t]
      exact ⟨γ', θ', fun _ _ => ⟨⟨a, b, h3⟩, h4, h5⟩⟩
    · exact ⟨γ, θ, fun h3 h4 => (h2 ⟨h3, h4⟩).elim⟩
  choose γ' θ' h' using h1
  have h2 : ∀ᶠ i in atTop, R i (w i) ∧
      (∃ a b : CriticalClass e.isFrame u (q' i), IsTrajectory e.isFrame u (q' i) a b (γ' i)) ∧
        IsCoulombGauge e.isFrame u (γ' i) (θ' i) ∧ IsCoulombPath u (γ' i) (θ' i) (w i) := by
    filter_upwards [hw 3] with i h2
    exact ⟨h2.1.2.2, h' i ⟨h2.1.1, h2.1.2.1⟩ fun t => (h2.2 t).imp fun α hα => (hα 3 le_rfl).trans
      (by norm_num)⟩
  refine ⟨γ', θ', w, tendsToPath_of_embed hu hu0 h hp hγ hθ hv (g' := fun _ _ => 1) (θ' := θ')
    (v' := w) ?_ fun m r hr => ?_, h2⟩
  · filter_upwards [h2] with i h3
    obtain ⟨-, ⟨a, b, h4⟩, h5, h6⟩ := h3
    simp only [BlownUp.gauge_one]
    exact ⟨h4.2.1, const_mem_gaugeGroup norm_one, h5, h6⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    filter_upwards [hw (max m k)] with i h3 t
    obtain ⟨α, hα⟩ := h3.2 t
    refine ⟨α, ((hα m (le_max_left _ _)).trans ?_).trans_lt hk⟩
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [le_max_right (m : ℝ) k])

end MonopoleFloer
