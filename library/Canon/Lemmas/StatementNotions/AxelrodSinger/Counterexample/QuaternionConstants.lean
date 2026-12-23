/-
The structure constants of the unit quaternions.
-/
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Turn

/-!
# The structure constants of the unit quaternions

The inner product for which the right-invariant frame is orthonormal at the identity is invariant.
In this frame the bracket is twice the cross product, so the structure constants are plus or minus
two for three different indices and zero otherwise.

* `StatementNotions.Berger.bilin_props`: the inner product.
* `StatementNotions.Berger.exists_basis_sum_structureConstant`: the sum of their squares.
-/

open Metric Module Gauge
open scoped Quaternion Manifold ContDiff Matrix

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The inner product of the Lie algebra is invariant. -/
theorem bilin_props : bilin.IsSymm ∧ (∀ x, x ≠ 0 → 0 < bilin x x) ∧
    IsInvariantUnderAdjointAction (𝓡 3) S3 bilin := by
  refine ⟨⟨fun x y => ?_⟩, fun x hx => ?_, fun b x y => ?_⟩
  · obtain ⟨a, rfl⟩ := (rightFrame (1 : S3)).surjective x
    obtain ⟨c, rfl⟩ := (rightFrame (1 : S3)).surjective y
    exact (bilin_rightFrame a c).trans ((real_inner_comm c a).trans (bilin_rightFrame c a).symm)
  · obtain ⟨a, rfl⟩ := (rightFrame (1 : S3)).surjective x
    rw [bilin_rightFrame]
    exact real_inner_self_pos.2 fun h => hx (by rw [h]; exact map_zero (rightFrame (1 : S3)))
  · obtain ⟨a, rfl⟩ := (rightFrame (1 : S3)).surjective x
    obtain ⟨c, rfl⟩ := (rightFrame (1 : S3)).surjective y
    rw [adjoint_rightFrame, adjoint_rightFrame, bilin_rightFrame, bilin_rightFrame]
    exact (turnEquiv b).inner_map_map a c

/-- The squares of the structure constants of the unit quaternions in an orthonormal basis have
sum 24. -/
theorem exists_basis_sum_structureConstant :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)),
      (∀ i j, bilin (b i) (b j) = if i = j then 1 else 0) ∧
      ∑ i, ∑ j, ∑ k, structureConstant (𝓡 3) (G := S3) bilin b i j k ^ 2 = 24 := by
  let f := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let b₀ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (rightFrame (1 : S3))
  have hb : ∀ i, b₀.reindex f (f i) = rightFrame (1 : S3) (EuclideanSpace.single i 1) := fun i => by
    rw [Basis.reindex_apply, f.symm_apply_apply]
    exact (Basis.map_apply _ _ i).trans (congrArg (rightFrame (1 : S3)) (by simp))
  refine ⟨b₀.reindex f, fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨j, rfl⟩ := f.surjective j
    rw [hb, hb]
    refine (bilin_rightFrame _ _).trans ?_
    simp [EuclideanSpace.inner_single_left]
  · have h : ∀ i j k : Fin 3, structureConstant (𝓡 3) (G := S3) bilin (b₀.reindex f) (f i) (f j)
        (f k) = inner ℝ (EuclideanSpace.single i (1 : ℝ)) ((2 : ℝ) • WithLp.toLp 2
          ((EuclideanSpace.single j (1 : ℝ)).ofLp ⨯₃ (EuclideanSpace.single k (1 : ℝ)).ofLp)) := by
      intro i j k
      rw [structureConstant_eq, hb, hb, hb]
      exact (congrArg (bilin _) (lie_rightFrame _ _)).trans (bilin_rightFrame _ _)
    simp only [← f.sum_comp, h, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp [cross_apply]
    norm_num

end StatementNotions.Berger

end
