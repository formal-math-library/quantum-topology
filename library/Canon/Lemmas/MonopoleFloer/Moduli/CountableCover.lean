/-
Countable covers of the trajectories.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.GenericParameters
import Canon.Lemmas.MonopoleFloer.BlownUp.TrajectoryCharts
import Canon.Lemmas.MonopoleFloer.Moduli.AllOrders
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryGauges

/-!
# Countable covers of the trajectories

A set of trajectories is covered by countably many of its neighbourhoods.  For in Coulomb gauge the
trajectories are paths with limits in a separable Hilbert space, and paths near each other are near
in every order.

## Main result

* `MonopoleFloer.exists_countable_cover`: the covers.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Filter Set Manifold
open UniformSpace (Completion)
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.InstantonKnot (countable_of_eigenvalues)
open SeibergWitten (contMDiff_direction)
open SemilinearFlow (isSeparable_setOf_tendsto rotate_zero separableSpace_of_countable)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Countably many neighbourhoods** cover a set of trajectories. -/
theorem exists_countable_cover
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {S : Set (ℝ → BlownUp Y)}
    (hS : ∀ γ ∈ S, ∃ a b : CriticalClass he u q, IsTrajectory he u q a b γ)
    {V : (ℝ → BlownUp Y) → Set (ℝ → BlownUp Y)} (hV : ∀ γ ∈ S, ∀ γ' : ℕ → ℝ → BlownUp Y,
      (∀ i, γ' i ∈ S) → TendsToPath he u γ' γ → ∃ i, γ' i ∈ V γ) :
    ∃ C ⊆ S, C.Countable ∧ S ⊆ ⋃ γ ∈ C, V γ := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨Q, hQ⟩ := exists_tameFamily_zero (e := e) hu hu0 (Fin 0 → ℝ)
  obtain ⟨ι, b, lam, J, N, h⟩ := exists_isCoulombFlow (hT := hT) hu hu0 hq Q 1
  simp only [hQ, LinearMap.zero_apply, add_zero] at h
  have := countable_of_eigenvalues h.exists_finset
  have := separableSpace_of_countable b
  have : SecondCountableTopology (Completion (FrameFields e.isFrame SpinorPair)) :=
    UniformSpace.secondCountable_of_separable _
  -- the trajectories in Coulomb gauge
  choose a a' hγ using fun γ : S => hS γ γ.2
  choose θ hθ using fun γ => (hγ γ).exists_isCoulombGauge hu hu0
  choose v _ _ _ _ hv _ using fun γ => (hθ γ).exists_isCoulombPath hu hu0 hq (hγ γ) (hT := hT)
  choose x x' y _ hy using fun γ => h.exists_isFlowLine_embed_ne_zero (ε := 0) hu hu0
    (fun _ => hq) (hγ γ) (.inl rfl) (hθ γ) (hv γ)
  have : SecondCountableTopology {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair) |
      ∃ x x', Tendsto y atBot (𝓝 x) ∧ Tendsto y atTop (𝓝 x')} :=
    isSeparable_setOf_tendsto.secondCountableTopology
  let f (γ : S) : {y : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair) |
      ∃ x x', Tendsto y atBot (𝓝 x) ∧ Tendsto y atTop (𝓝 x')} :=
    ⟨y γ 0, _, _, (hy γ 0).2.tendsto_atBot, (hy γ 0).2.tendsto_atTop⟩
  let _ : TopologicalSpace S := .induced f inferInstance
  have := TopologicalSpace.secondCountableTopology_induced S _ f
  have key (γ : S) : {γ' : S | γ'.1 ∈ V γ} ∈ 𝓝 γ := by
    rw [nhds_induced]
    by_contra h0
    obtain ⟨γ', h1, h2⟩ := exists_seq_forall_of_frequently (not_eventually.1 h0)
    have h3 := (continuous_subtype_val.tendsto _).comp (tendsto_comap_iff.1 h1)
    obtain ⟨i, hi⟩ := hV γ γ.2 (fun i => γ' i) (fun i => (γ' i).2) <|
      h.tendsToPath hu hu0 (fun _ => hq) (hγ γ) (.inl rfl) (hθ γ) (hv γ) (ε := 0) (n := 0)
        (w := fun i => v (γ' i)) (α := fun _ _ => 0) (θ' := fun i => θ (γ' i))
        (fun r hr => .of_forall fun i s t => by
          rw [sub_self, abs_zero]
          positivity)
        (fun r hr => (Metric.tendsto_nhds.1 h3 r hr).mono fun i hi t => by
          rw [rotate_zero, ContinuousLinearMap.id_apply, ← (hy (γ' i) 0).1, ← (hy γ 0).1,
            ← dist_eq_norm]
          exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hi.le)
        (.of_forall fun i => ⟨⟨_, _, hγ (γ' i)⟩, .inl rfl, hθ _, hv _⟩)
    exact h2 i hi
  obtain ⟨C, hC, hCS⟩ := TopologicalSpace.countable_cover_nhds key
  refine ⟨(↑) '' C, by simp, hC.image _, fun γ hγ => ?_⟩
  obtain ⟨γ₀, h0, h1⟩ := mem_iUnion₂.1 (hCS ▸ mem_univ (⟨γ, hγ⟩ : S))
  exact mem_iUnion₂.2 ⟨γ₀, mem_image_of_mem _ h0, h1⟩

end MonopoleFloer
