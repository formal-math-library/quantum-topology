/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass

/-!
# Connections with vanishing vector field subconverge to a critical point

Connections bounded in every order in some gauges have a subsequence that converges with all
derivatives, in those gauges, to a smooth connection.  When their vector fields tend to zero
uniformly, the limit is critical: the vector field is covariant and continuous for this
convergence.  This is the compactness used for the ends of bounded solutions.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_tendsto_of_bounded`: compactness with all derivatives.
* `FarTopology.InstantonClosed.exists_gauge_near_critical`: nearness to a critical point.
* `FarTopology.InstantonClosed.exists_gauge_near_critical_along`: the same along a path.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o}

/-- **Compactness with all derivatives.**  A sequence of connections with uniformly bounded
derivatives along the frame has a subsequence whose derivatives converge uniformly to those of a
connection. -/
theorem exists_subseq_tendsto_of_bounded {Y : ℕ → Form M} (hY : ∀ n, IsConnection (Y n))
    {B : List (Fin 3) → ℝ} (hB : ∀ n w i x, ‖e.iteratedDeriv w (Y n i) x‖ ≤ B w) :
    ∃ (φ : ℕ → ℕ) (β : Form M), StrictMono φ ∧ IsConnection β ∧ ∀ w, ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ i x, ‖e.iteratedDeriv w (Y (φ n) i) x - e.iteratedDeriv w (β i) x‖ ≤ ε := by
  have hjet : ∀ i k, ∃ R, ∀ n, jetNorm e.toFun k (Y n i) ≤ R := fun i k => by
    obtain ⟨K, -, hK⟩ := exists_jetNorm_iteratedDeriv_le e B k []
    exact ⟨K, fun n => hK _ (hY n i).1 fun w x => hB n w i x⟩
  -- one component after the other
  have hstep : ∀ s : Finset (Fin 3), ∃ (φ : ℕ → ℕ) (β : Form M), StrictMono φ ∧
      ∀ i ∈ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β i) ∧
        ∀ k, Tendsto (fun n => jetNorm e.toFun k (Y (φ n) i - β i)) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, 0, strictMono_id, fun i hi => by simp at hi⟩
    | insert j s hj ih =>
      obtain ⟨φ, β, hφ, hβ⟩ := ih
      obtain ⟨ψ, F, hψ, hF, hconv⟩ := exists_subseq_tendsto_jetNorm e.isFrame
        (fun n => (hY (φ n) j).1) fun k => (hjet j k).imp fun R hR n => hR (φ n)
      refine ⟨φ ∘ ψ, Function.update β j F, hφ.comp hψ, fun i hi => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self]
        exact ⟨hF, hconv⟩
      · rw [Function.update_of_ne hij]
        obtain ⟨h, h'⟩ := hβ i ((Finset.mem_insert.1 hi).resolve_left hij)
        exact ⟨h, fun k => (h' k).comp hψ.tendsto_atTop⟩
  obtain ⟨φ, β, hφ, hβ⟩ := hstep Finset.univ
  have hsm : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β i) := fun i => (hβ i (Finset.mem_univ i)).1
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  have hunif : ∀ w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x,
      ‖e.iteratedDeriv w (Y (φ n) i) x - e.iteratedDeriv w (β i) x‖ ≤ ε := fun w ε hε => by
    have h : ∀ i, ∀ᶠ n in atTop,
        K * jetNorm e.toFun (2 + w.length) (Y (φ n) i - β i) ≤ ε := fun i => by
      have h' := ((hβ i (Finset.mem_univ i)).2 (2 + w.length)).const_mul K
      rw [mul_zero] at h'
      exact h'.eventually (ge_mem_nhds hε)
    filter_upwards [eventually_all.2 h] with n hn i x
    rw [← iteratedDeriv_sub_apply e w (hY _ i).1 (hsm i)]
    exact ((hK _ (e.contMDiff_iteratedDeriv w ((hY _ i).1.sub (hsm i))) x).trans
      (mul_le_mul_of_nonneg_left (jetNorm_iteratedDeriv_le_add w 2 _) hK0)).trans (hn i)
  refine ⟨φ, β, hφ, fun i => ⟨hsm i, fun x => ?_⟩, hunif⟩
  refine tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp
    (show Tendsto (fun n => Y (φ n) i x) atTop (𝓝 (β i x)) from
      tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)))
    (tendsto_const_nhds.congr fun n => ((hY (φ n) i).2 x).symm)
  filter_upwards [hunif [] (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact (hn i x).trans_lt (half_lt_self hε)

variable {P : PerturbationFamily e} {π : P.Element}

/-- **Connections with vanishing vector field come near a critical point.**  If connections are in
some gauges bounded with all derivatives along the frame, uniformly, and their vector fields tend
to zero uniformly, then in suitable gauges they come arbitrarily near, infinitely often, to one
critical point. -/
theorem exists_gauge_near_critical {X : ℕ → Form M} (hX : ∀ n, IsConnection (X n))
    {B : List (Fin 3) → ℝ}
    (hjet : ∀ n, ∃ g ∈ gaugeGroup M,
      ∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (X n) i) x‖ ≤ B w)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (X n) i x‖ ≤ ε) :
    ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ γ ∈ criticalSet P π,
      ∀ ε > 0, ∃ᶠ n in atTop, ∀ i x, ‖gaugeTransform e (g n) (X n) i x - γ i x‖ ≤ ε := by
  choose g hg hgB using hjet
  have hY : ∀ n, IsConnection (gaugeTransform e (g n) (X n)) := fun n =>
    isConnection_gaugeTransform e (hg n) (hX n)
  obtain ⟨φ, β, hφ, hβ, hconv⟩ := exists_subseq_tendsto_of_bounded hY hgB
  have hd : ∀ x i j, Tendsto (fun n => e.deriv i (gaugeTransform e (g (φ n)) (X (φ n)) j) x)
      atTop (𝓝 (e.deriv i (β j) x)) := fun x i j =>
    Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [hconv [i] (ε / 2) (half_pos hε)] with n hn
      rw [dist_eq_norm]
      exact (hn j x).trans_lt (half_lt_self hε)
  refine ⟨g, hg, β, ⟨hβ, funext fun a => funext fun x => ?_⟩, fun ε hε => ?_⟩
  · refine tendsto_nhds_unique (tendsto_vectorField (fun n => hY (φ n)) hβ x (hd x) (hconv []) a)
      (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [hφ.tendsto_atTop.eventually (hv (ε / 2) (half_pos hε))] with n hn
    rw [Pi.zero_apply, Pi.zero_apply, dist_zero_right,
      norm_vectorField_gaugeTransform P π (hX _) (hg _)]
    exact (hn a x).trans_lt (half_lt_self hε)
  · exact hφ.tendsto_atTop.frequently (hconv [] ε hε).frequently

/-- **The compactness along a path.**  A path bounded with all derivatives along the frame in some
gauge at each time of a set has, along every sequence of these times at which the vector field
tends to zero, a critical point near it in suitable gauges infinitely often. -/
theorem exists_gauge_near_critical_along {A : ℝ → Form M} {S : Set ℝ}
    (hA : ∀ t, IsConnection (A t))
    (hjet : ∃ B : List (Fin 3) → ℝ, ∀ t ∈ S, ∃ g ∈ gaugeGroup M,
      ∀ w i x, ‖e.iteratedDeriv w (gaugeTransform e g (A t) i) x‖ ≤ B w)
    {s : ℕ → ℝ} (hs : ∀ n, s n ∈ S)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖vectorField P π (A (s n)) i x‖ ≤ ε) :
    ∃ g : ℕ → M → ℍ[ℝ], (∀ n, g n ∈ gaugeGroup M) ∧ ∃ γ ∈ criticalSet P π,
      ∀ ε > 0, ∃ᶠ n in atTop, ∀ i x, ‖gaugeTransform e (g n) (A (s n)) i x - γ i x‖ ≤ ε :=
  hjet.elim fun _ hB => exists_gauge_near_critical (fun n => hA (s n)) (fun n => hB _ (hs n)) hv

end FarTopology.InstantonClosed

end
