/-
A framed zero-sphere filling the first summand of `S⁰ ⊔ P`, for a manifold `P` of dimension zero.
-/
import Canon.Manifold.FramedSphere
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# A framed zero-sphere in `S⁰ ⊔ P`

Let `P` be an oriented manifold of dimension zero.  The map `S⁰ × D⁰ → S⁰ ⊔ P` carrying `(x, y)`
to the point `-x` of the first summand is a framed `0`-sphere in `S⁰ ⊔ P`, whose image is the
first summand: `Manifold.FramedSphere.exists_embedding_inl_neg`.
-/

open scoped Manifold Topology ContDiff
open Module Metric Set

noncomputable section

namespace Manifold

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P]

/-- The map `S⁰ × ℝ⁰ → S⁰ ⊔ P`, `(x, y) ↦ -x` in the first summand, is smooth. -/
theorem contMDiff_inl_neg_fst_sphere_zero_sum :
    ContMDiff ((𝓡 0).prod (𝓡 0)) (𝓡 0) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0) =>
        (Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1) :
          sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕ P)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  exact ContMDiff.inl.comp (((contMDiff_sphereEquiv (n := 0) _).of_le le_top).comp contMDiff_fst)

variable [IsManifold (𝓡 0) ∞ P]

/-- The map `S⁰ × ℝ⁰ → S⁰ ⊔ P`, `(x, y) ↦ -x` in the first summand, reverses orientation at every
point, whatever the orientation of `P`. -/
theorem Orientation.preservesAt_neg_inl_neg_fst_sphere_zero_sum (oP : Orientation (𝓡 0) P)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0)) :
    ((sphereOrientation 0).prod (Orientation.euclidean 0)).PreservesAt
      (-((sphereOrientation 0).sum oP))
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 × EuclideanSpace ℝ (Fin 0) =>
        (Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1) :
          sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕ P)) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  have h1 := Orientation.preservesAt_fst_sphere_prod_zero 0 (sphereOrientation 0) p
  have h2 : (sphereOrientation 0).PreservesAt (-sphereOrientation 0)
      (sphereEquiv (LinearIsometryEquiv.neg ℝ)) p.1 :=
    (reverses_sphereEquiv_iff 0 _).2 det_neg_euclideanSpace_one_neg p.1
  rw [Orientation.neg_sum]
  exact (Orientation.preservesAt_inl_comp_iff _ _ _ _ p).2
    (h2.comp h1 ((contMDiff_sphereEquiv (n := 0) _).mdifferentiable (by simp) p.1)
      mdifferentiableAt_fst)

/-- For an oriented manifold `P` of dimension zero, the map `S⁰ × D⁰ → S⁰ ⊔ P` carrying `(x, y)`
to the point `-x` of the first summand is a framed `0`-sphere, and its image is the first
summand. -/
theorem FramedSphere.exists_embedding_inl_neg [T2Space P] (oP : Orientation (𝓡 0) P) :
    ∃ S : FramedSphere.Embedding ((sphereOrientation 0).sum oP) 0 0,
      (∀ p, S.toFun p = Sum.inl (-p.1)) ∧ range S.toFun = range Sum.inl := by
  have hneg : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      sphereEquiv (LinearIsometryEquiv.neg ℝ) x = -x := fun x => Subtype.ext (by simp)
  refine ⟨{ toFun := fun p => Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) p.1)
            injective' := fun p q h => Prod.ext
              ((sphereEquiv (LinearIsometryEquiv.neg ℝ)).injective (Sum.inl_injective h))
              (Subtype.ext (Subsingleton.elim _ _))
            exists_extension' := ⟨_, contMDiff_inl_neg_fst_sphere_zero_sum, fun _ => rfl,
              fun _ => Orientation.preservesAt_neg_inl_neg_fst_sphere_zero_sum oP _⟩ },
    fun p => congrArg Sum.inl (hneg p.1), ?_⟩
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(-x, ⟨0, by simp⟩), by
      change Sum.inl (sphereEquiv (LinearIsometryEquiv.neg ℝ) (-x)) = Sum.inl x
      rw [hneg, neg_neg]⟩

end Manifold
