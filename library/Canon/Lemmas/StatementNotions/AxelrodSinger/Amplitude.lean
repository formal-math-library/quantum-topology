/-
The contribution of the connected graphs exists and is unique.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphIntegrals

/-!
# The contribution of the connected graphs exists

Around an acyclic flat connection on a framed manifold every metric has a propagator with its
smooth part on the diagonal, and every trivalent graph has an integral that all of these share.  So
the contribution of the connected graphs exists and is unique.

## Main results

* `StatementNotions.AxelrodSinger.existsUnique_isLoopContribution`: the contribution.
-/

open Set Module Jacobi Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}

/-- **The contribution of the connected graphs exists and is unique.** -/
theorem existsUnique_isLoopContribution (X : FramedFlatBundle 𝓘(ℝ, E) G)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) {l : ℕ} (hl : 1 ≤ l) :
    ∃! r, IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
      ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B l r := by
  have : NeZero (2 * l) := ⟨by omega⟩
  obtain ⟨⟨L, hL, hs⟩, hex⟩ := exists_isGraphIntegral X hB hΘ g
  choose J hJ using fun D : Diagram (Fin (2 * l)) Empty => hex D
  refine ⟨_, ⟨hL.1, hΘ, ⟨L, hL, hs⟩, fun L hL hs => ⟨J, fun D _ => hJ D L hL hs, rfl⟩⟩,
    fun r hr => ?_⟩
  obtain ⟨J', hJ', rfl⟩ := hr.2.2.2 L hL hs
  exact congrArg (_ * ·) (finsum_mem_congr rfl fun D hD =>
    isGraphIntegral_unique (hJ' D hD) (hJ D L hL hs))

end StatementNotions.AxelrodSinger

end
