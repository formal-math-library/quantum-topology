/-
Compact one-manifolds as finite unions of closed curves.
-/
import Canon.Lemmas.ComplementaryLemmas.SingleEndPoint
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.Topology.LineOrCircle

/-!
# Compact one-manifolds as closed curves

The components of a compact one-manifold without boundary are circles, and there are finitely many.
The exponential covers them by curves of period `2π`.

## Main results

* `Manifold.exists_periodic_curves`: a compact one-manifold is a finite disjoint union of closed
  curves, in any universe.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]

/-- A component of a compact one-manifold is covered by a curve of period `2π`. -/
theorem exists_periodic_curve (b : M) :
    ∃ g : ℝ → M, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ g ∧ range g = connectedComponent b ∧
      ∀ s t, g s = g t ↔ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) M
  let U : TopologicalSpace.Opens M := ⟨connectedComponent b, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  obtain ⟨e⟩ : Nonempty (U ≃ₜ Circle) := by
    rcases OpenArc.nonempty_homeomorph_real_or_circle
      (ComplementaryLemmas.EndPoint.exists_isOpenEmbedding_real (S := U)) with ⟨⟨e⟩⟩ | h
    · exact absurd e.compactSpace (not_compactSpace_iff.2 inferInstance)
    · exact h
  obtain ⟨o⟩ := IsOrientableB.of_homeomorph ⟨Surface.circleOrientation⟩ e.symm
  obtain ⟨σ, -⟩ := exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin o
  refine ⟨fun t => (σ (Circle.exp t)).1, fun t => ?_, ?_, fun s t => ?_⟩
  · have h := isLocalDiffeomorph_circleExp_mul (n := ∞) one_ne_zero t
    simp only [one_mul] at h
    exact (h.comp _ _ (σ.isLocalDiffeomorph _)).comp _ _ (isLocalDiffeomorph_subtype_val U _)
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t, rfl⟩
      exact (σ (Circle.exp t)).2
    · obtain ⟨u, hu⟩ := Circle.exp_surjective (σ.symm ⟨y, hy⟩)
      exact ⟨u, by simp only [hu, σ.apply_symm_apply]⟩
  · rw [Subtype.val_inj, (EquivLike.injective σ).eq_iff, Circle.exp_eq_exp]
    exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

variable (M) in
/-- **Compact one-manifolds are finite disjoint unions of closed curves** of period `2π`. -/
theorem exists_periodic_curves :
    ∃ (n : ℕ) (g : Fin n → ℝ → M), (∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (g i)) ∧
      (∀ x, ∃ i t, g i t = x) ∧
      ∀ i j s t, g i s = g j t ↔ i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents M)
  choose b hb using fun k => ConnectedComponents.surjective_coe (e.symm k)
  choose g hg hgr hgp using fun k => exists_periodic_curve (b k)
  refine ⟨n, g, hg, fun x => ?_, fun i j s t => ⟨fun h => ?_, ?_⟩⟩
  · have hx : x ∈ range (g (e x)) := by
      rw [hgr, ← ConnectedComponents.coe_eq_coe', hb, e.symm_apply_apply]
    exact ⟨_, hx⟩
  · obtain rfl : i = j := by
      refine e.symm.injective ?_
      rw [← hb, ← hb, ConnectedComponents.coe_eq_coe]
      have h1 : g i s ∈ connectedComponent (b i) := hgr i ▸ mem_range_self s
      have h2 : g i s ∈ connectedComponent (b j) := hgr j ▸ h ▸ mem_range_self t
      rw [connectedComponent_eq h1, connectedComponent_eq h2]
    exact ⟨rfl, (hgp i s t).1 h⟩
  · rintro ⟨rfl, h⟩
    exact (hgp i s t).2 h

end Manifold
