/-
Every orientation of `S¹ × Sⁿ` is carried to the opposite one by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# Reversing the orientation of `S¹ × Sⁿ`

The reflection of the sphere `Sⁿ` in a coordinate hyperplane reverses its orientation; its
product with the identity of the circle is a diffeomorphism of `S¹ × Sⁿ` that reverses every
orientation, the product being connected for `n ≥ 1`.

* `Manifold.Orientation.diffeomorphic_neg_circle_prod_sphere`: every orientation of `S¹ × Sⁿ`,
  `n ≥ 1`, is diffeomorphic to the opposite orientation.
-/

open scoped Manifold ContDiff
open Metric Set Module

namespace Manifold

/-- Every orientation of `S¹ × Sⁿ`, `n ≥ 1`, is carried to the opposite orientation by a
diffeomorphism: the identity of the circle times the reflection of the sphere in a coordinate
hyperplane. -/
theorem Orientation.diffeomorphic_neg_circle_prod_sphere {n : ℕ} (hn : 0 < n)
    (o : Orientation ((𝓡 1).prod (𝓡 n))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o.Diffeomorphic (-o) := by
  have hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hv : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by simp
  set R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.reflection with hR
  have hdet : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) < 0 := by
    have h1 := (Submodule.span ℝ
      {(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    exact h1.trans_lt (by norm_num)
  have hc : ∀ B : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      ContMDiff (𝓡 n) (𝓡 n) ∞ (sphereEquiv B) := fun B =>
    (contMDiff_sphereEquiv (n := n) B).of_le le_top
  let D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨sphereEquiv R, hc _, hc (LinearIsometryEquiv.symm _)⟩
  have hA := (reverses_sphereEquiv_iff n R).2 hdet
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hn
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  refine ⟨(Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr D, fun q => ?_⟩
  have h₀ : (Surface.circleOrientation.prod (sphereOrientation n)).PreservesAt
      (-(Surface.circleOrientation.prod (sphereOrientation n)))
      (Prod.map id (sphereEquiv R)) q := by
    have h := Orientation.PreservesAt.prodMap (p := q)
      (Orientation.preservesAt_id Surface.circleOrientation q.1) (hA q.2)
      mdifferentiableAt_id (((hc R) q.2).mdifferentiableAt (by simp))
    rw [Orientation.prod_neg] at h
    exact h
  rcases Orientation.eq_or_eq_neg o
    (Surface.circleOrientation.prod (sphereOrientation n)) with h | h
  · rw [h]
    exact h₀
  · rw [h]
    exact Orientation.preservesAt_neg_neg_iff.2 h₀

end Manifold
