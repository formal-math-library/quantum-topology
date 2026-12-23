import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Step
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints

/-!
# Every compact set of a surface lies in a network

Adding one square after another to the empty network covers any compact set of a surface without
boundary.

## Main results

* `Canon.exists_isSegmentNetwork`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] in
/-- Every point is the centre of a chart defined on the whole of `ℝ × ℝ`. -/
theorem exists_planeParametrisation (x : X) : ∃ φ : ℝ × ℝ → X,
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ ∧ Injective φ ∧ φ 0 = x := by
  obtain ⟨c, hc, hemb, -, h0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) isOpen_univ (mem_univ x)
  set L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  exact ⟨c ∘ L.symm, fun p => (L.symm.toDiffeomorph.isLocalDiffeomorph p).comp (K := 𝓡 2) (P := X)
    (hc _), hemb.injective.comp L.symm.injective, by simp [h0]⟩

/-- A compact set lies in the part cut by a network that contains the given finitely many points
of that part. -/
theorem exists_isSegmentNetwork {K P : Set X} (hK : IsCompact K) (hP : P.Finite) :
    ∃ (G : Set (ChartSegment X)) (M : Set X), IsSegmentNetwork G P M ∧ K ⊆ M := by
  choose φ hφ hi h0 using fun x : X => exists_planeParametrisation x
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => φ x '' Metric.ball 0 1) fun x _ =>
    ((hφ x).isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self one_pos, h0 x⟩
  suffices h : ∀ t : Finset X, ∃ (G : Set (ChartSegment X)) (M : Set X),
      IsSegmentNetwork G P M ∧ ∀ x ∈ t, φ x '' Metric.ball 0 1 ⊆ M by
    obtain ⟨G, M, hG, hM⟩ := h t
    exact ⟨G, M, hG, ht.trans (iUnion₂_subset hM)⟩
  intro t
  classical
  induction t using Finset.induction with
  | empty => exact ⟨∅, ∅, isSegmentNetwork_empty P, by simp⟩
  | @insert x t _ ih =>
    obtain ⟨G, M, hG, hM⟩ := ih
    obtain ⟨G', M', hG', hsub, hball⟩ := hG.exists_step hP (hφ x) (hi x)
    exact ⟨G', M', hG',
      Finset.forall_mem_insert _ _ _ |>.2 ⟨hball, fun y hy => (hM y hy).trans hsub⟩⟩

end Canon
