/-
The growth of the rate along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Limits.RateSpread

/-!
# The growth of the rate along trajectories

Along the trajectories of monopole Floer theory the rate grows by a bounded amount at most, whatever
the classes at their ends.

## Main result

* `MonopoleFloer.exists_rate_le_add_of_isTrajectory`: the bound.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **The rate grows by a bounded amount** along trajectories. -/
theorem exists_rate_le_add_of_isTrajectory
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hf : HasFlatConnection he u)
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    ∃ M, ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ → ∀ s t, s ≤ t →
      rate he u q (γ t) ≤ rate he u q (γ s) + M := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨Q, -⟩ := hq.exists_tameFamily
  obtain ⟨B, hB⟩ := hq.linear_bound
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isLinearlyBounded hu hu0 hf B
  obtain ⟨M, hM⟩ := exists_rate_le hu hu0 hq ℝ A hN
  refine ⟨M, fun a b γ hγ s t hst => ?_⟩
  have hQ : TendsToPerturbation Q 0 q 0 (fun n => 1 / ((n : ℝ) + 1)) fun _ => q :=
    ⟨contDiff_const, fun _ _ => rfl, tendsto_const_nhds, fun n => Nat.one_div_pos_of_nat,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun n => by
        simp [radialTerm, funext_iff, Prod.ext_iff]⟩
  obtain ⟨n, hn⟩ := (hM Q 0 0 _ _ hQ (rate e.isFrame u q (γ s))).exists
  exact hn γ (s - 4) (t + 4) s t ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩
    (hA q hq hB a b γ hγ _ _) (by linarith) hst le_rfl le_rfl

end MonopoleFloer
