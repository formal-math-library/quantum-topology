/-
Pointed limits of orientable manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.EventualPullback
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedEmbeddings

/-!
# Limits of orientable manifolds

The maps of a pointed limit are eventually local diffeomorphisms on each compact set, so the
limit of orientable manifolds is orientable.

* `Riemannian.IsPointedLimit.isOrientableB`: the statement.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Riemannian

variable {n : ℕ} {ι : Type*} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- A pointed limit of orientable manifolds is orientable. -/
theorem IsPointedLimit.isOrientableB [l.NeBot] (hF : IsPointedLimit l g x h p F)
    (hM : ∀ i, Manifold.IsOrientableB (𝓡 n) (M i)) : Manifold.IsOrientableB (𝓡 n) H := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  have : LocallyConnectedSpace H :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) H
  refine Manifold.IsOrientableB.of_eventually_bijective_mfderiv (l := l) hM F fun y => ?_
  obtain ⟨K, hK, hy⟩ := exists_compact_mem_nhds y
  refine ⟨K, hy, ?_⟩
  filter_upwards [hF.smooth K hK, hF.eventually_bijective_mfderiv hK] with i hs hb z hz
  exact ⟨(hs z hz).of_le (WithTop.coe_le_coe.2 le_top), hb z hz⟩

end Riemannian
