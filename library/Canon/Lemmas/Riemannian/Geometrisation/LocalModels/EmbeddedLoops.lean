/-
Loops of bounded range in an embedded large ball of a model.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.CompactPiece

/-!
# Loops near the centre of a large ball

If `π₁(X)` has an abelian subgroup of finite index and the balls about `p` are path connected,
then for each radius there is a larger one such that every map of the larger ball into a space
sends the loops of the smaller one, at any of its points, into a finitely generated subgroup with
an abelian subgroup of finite index.

## Main results

* `LocalModels.exists_radius_virtuallyAbelian`.
-/

open Set

namespace LocalModels

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- **Loops in embedded balls.** -/
theorem exists_radius_virtuallyAbelian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {p : X} (hball : ∀ r : ℝ, 0 < r → IsPathConnected (Metric.ball p r))
    (A : Subgroup (FundamentalGroup X p)) [A.FiniteIndex]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (r : ℝ) :
    ∃ R, r < R ∧ ∀ {M : Type*} [TopologicalSpace M] (f : C(Metric.ball p R, M))
      (q : Metric.ball p R), dist (q : X) p < r →
      ∃ F : Subgroup (FundamentalGroup M (f q)), F.FG ∧
        (∀ δ : Path q q, (∀ t, dist (δ t : X) p < r) →
          FundamentalGroup.map f q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∈ F) ∧
        ∃ B : Subgroup F, B.FiniteIndex ∧ ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
  have : PathConnectedSpace X :=
    { nonempty := ⟨p⟩
      joined := fun y z => by
        have hy : 0 < dist y p + dist z p + 1 := by positivity
        exact ((hball _ hy).joinedIn y (Metric.mem_ball.2 (by linarith [dist_nonneg (x := z) (y := p)]))
          z (Metric.mem_ball.2 (by linarith [dist_nonneg (x := y) (y := p)]))).joined }
  obtain ⟨W, hW, hKW, h⟩ := exists_compact_virtuallyAbelian E A hA (isCompact_closedBall p r)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball p).1 hW.isBounded
  refine ⟨max R (r + 1), (lt_add_one r).trans_le (le_max_right _ _), fun {M} _ f q hq => ?_⟩
  have hWB : ∀ y ∈ W, y ∈ Metric.ball p (max R (r + 1)) := fun y hy =>
    Metric.ball_subset_ball (le_max_left _ _) (hR hy)
  obtain ⟨F, hF, hmem, hB⟩ := h (f.comp ⟨fun y : W => ⟨y, hWB y y.2⟩,
    continuous_subtype_val.subtype_mk _⟩) ⟨q, hKW (Metric.mem_closedBall.2 hq.le)⟩
    (Metric.mem_closedBall.2 hq.le)
  refine ⟨F, hF, fun δ hδ => ?_, hB⟩
  let δ' : Path (⟨q, hKW (Metric.mem_closedBall.2 hq.le)⟩ : W)
      ⟨q, hKW (Metric.mem_closedBall.2 hq.le)⟩ :=
    { toFun := fun t => ⟨δ t, hKW (Metric.mem_closedBall.2 (hδ t).le)⟩
      continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val δ.source :)
      target' := Subtype.ext (congrArg Subtype.val δ.target :) }
  exact hmem δ' fun t => Metric.mem_closedBall.2 (hδ t).le

end LocalModels
