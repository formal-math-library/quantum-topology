/-
Compact metric manifolds are neighbourhood retracts.
-/
import Canon.Lemmas.HomotopyFinite.NeighbourhoodExtension
import Canon.TopManifold.Basic
import Mathlib.Topology.MetricSpace.Kuratowski

/-!
# Neighbourhood retraction of a compact metric manifold

A compact metric manifold, possibly with boundary, sits isometrically in the space of bounded
sequences, and there it is a retract of an open neighbourhood.  By compactness a point of the
ambient space close to the image of `x` is retracted close to `x`, uniformly in `x`.

## Main results

* `TopologicalFour.exists_isOpen_retraction`: the retraction.
* `TopologicalFour.exists_ball_retraction`: the uniform estimate.
-/

open Set Topology HomotopyFinite ENNReal

noncomputable section

namespace TopologicalFour

variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]

/-- A compact metric manifold is a retract of an open set of the space of bounded sequences,
along its Kuratowski embedding. -/
theorem exists_isOpen_retraction {n : ℕ} (hX : TopManifold.IsTopologicalManifold n X) :
    ∃ (N : Set (lp (fun _ : ℕ => ℝ) ∞)) (r : lp (fun _ : ℕ => ℝ) ∞ → X),
      IsOpen N ∧ range (kuratowskiEmbedding X) ⊆ N ∧ ContinuousOn r N ∧
        ∀ x, r (kuratowskiEmbedding X x) = x := by
  classical
  have hchart : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      HasNeighbourhoodExtension (lp (fun _ : ℕ => ℝ) ∞) V := by
    intro x
    rcases hX.2.2 x with ⟨Φ, hx⟩ | ⟨_, Φ, hx, -⟩
    · exact ⟨_, Φ.open_source, hx, hasNeighbourhoodExtension_source Φ⟩
    · have : TietzeExtension.{0} (EuclideanHalfSpace n) :=
        TietzeExtension.of_retract (Z := EuclideanSpace ℝ (Fin n))
          ⟨modelWithCornersEuclideanHalfSpace n, (modelWithCornersEuclideanHalfSpace n).continuous⟩
          ⟨(modelWithCornersEuclideanHalfSpace n).symm,
            (modelWithCornersEuclideanHalfSpace n).continuous_symm⟩
          (ContinuousMap.ext (modelWithCornersEuclideanHalfSpace n).left_inv)
      exact ⟨_, Φ.open_source, hx, hasNeighbourhoodExtension_source Φ⟩
  choose V hVo hxV hV using hchart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ =>
    mem_iUnion.2 ⟨x, hxV x⟩
  set ι := kuratowskiEmbedding X with hι
  have hemb : IsClosedEmbedding ι := (kuratowskiEmbedding.isometry X).isClosedEmbedding
  have hcont : ContinuousOn (Function.invFun ι) (range ι) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hemb.isEmbedding.toHomeomorph.symm.continuous.congr fun y => ?_
    obtain ⟨m, hm⟩ := hemb.isEmbedding.toHomeomorph.surjective y
    subst hm
    rw [Homeomorph.symm_apply_apply]
    exact (Function.leftInverse_invFun hemb.injective m).symm
  obtain ⟨U, g, hU, hrU, -, hg, -, hgf⟩ :=
    hasNeighbourhoodExtension_biUnion t V hVo hV univ isOpen_univ ht univ (range ι)
      (Function.invFun ι) isOpen_univ hemb.isClosed_range (hcont.mono inter_subset_left)
      (mapsTo_univ _ _)
  rw [inter_univ] at hrU hgf
  exact ⟨U, g, hU, hrU, hg, fun x => (hgf ⟨x, rfl⟩).trans (Function.leftInverse_invFun hemb.injective x)⟩

/-- Ambient points close to the image of `x` are retracted close to `x`, uniformly in `x`. -/
theorem exists_ball_retraction {n : ℕ} (hX : TopManifold.IsTopologicalManifold n X) :
    ∃ r : lp (fun _ : ℕ => ℝ) ∞ → X, (∀ x, r (kuratowskiEmbedding X x) = x) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x, ContinuousOn r (Metric.ball (kuratowskiEmbedding X x) δ) ∧
        ∀ y ∈ Metric.ball (kuratowskiEmbedding X x) δ, dist (r y) x < ε := by
  obtain ⟨N, r, hN, hιN, hr, hrι⟩ := exists_isOpen_retraction hX
  refine ⟨r, hrι, fun ε hε => ?_⟩
  set ι := kuratowskiEmbedding X
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric
    (isCompact_range (kuratowskiEmbedding.isometry X).continuous)
    (c := fun x : X => N ∩ r ⁻¹' Metric.ball x (ε / 2))
    (fun x => hr.isOpen_inter_preimage hN Metric.isOpen_ball)
    (by
      rintro _ ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨x, hιN ⟨x, rfl⟩, by
        change dist (r (ι x)) x < ε / 2
        rw [hrι, dist_self]
        linarith⟩)
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨x', hx'⟩ := hsub _ ⟨x, rfl⟩
  refine ⟨hr.mono fun y hy => (hx' hy).1, fun y hy => ?_⟩
  have h₁ : dist (r y) x' < ε / 2 := (hx' hy).2
  have h₂ : dist (r (ι x)) x' < ε / 2 := (hx' (Metric.mem_ball_self hδ)).2
  rw [hrι] at h₂
  linarith [dist_triangle_right (r y) x x']

end TopologicalFour
