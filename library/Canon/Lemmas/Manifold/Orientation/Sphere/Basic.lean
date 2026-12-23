/-
Positive bases of the tangent spaces of the sphere.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.SphereTangent
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Positive bases of the tangent spaces of the sphere

* `Manifold.basis_orientation_eq_sphereOrientation_iff`: a basis `v₁, …, vₙ` of the tangent space at
  `x` is positive exactly when `det (x, dι v₁, …, dι vₙ) > 0`;
* `Manifold.eq_sphereOrientation_or_eq_neg`: for `n ≥ 1` the sphere has exactly the two orientations
  `±` the standard one;
* `Manifold.sphereForm_apply`: the value of the volume form of the sphere on a family of tangent
  vectors is the determinant of the position vector followed by the images of the tangent vectors in
  the ambient space.
* `Manifold.sphereOrientation_toFun`: the standard orientation of the sphere at a point is the ray
  of the volume form there.
* `Manifold.map_sphereOrientation_eq_iff`: let `A'` be a linear equivalence between the tangent
  spaces of the sphere at `x` and `y` which, read in the ambient space, is the restriction of a
  linear map `L` with `L x = y`.
* `Manifold.preserves_sphereEquiv_iff`: the restriction to the unit sphere of a linear isometry of
  `ℝⁿ⁺¹` preserves the standard orientation of the sphere exactly when the isometry has positive
  determinant.
-/

open scoped Manifold Topology
open Module

namespace Manifold

/-- The value of the volume form of the sphere on a family of tangent vectors is the determinant
of the position vector followed by the images of the tangent vectors in the ambient space. -/
theorem sphereForm_apply (n : ℕ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x) :
    sphereForm n x v = (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x (v (finCongr finrank_euclideanSpace_fin.symm j))) :=
  rfl

/-- The standard orientation of the sphere at a point is the ray of the volume form there. -/
theorem sphereOrientation_toFun (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereOrientation n).toFun x = rayOfNeZero ℝ (sphereForm n x) (sphereForm_ne_zero n x) :=
  rfl

/-- A basis of the tangent space of the sphere at `x` is positively oriented for the standard
orientation exactly when `x` followed by the images of the basis vectors in the ambient space
has positive determinant. -/
theorem basis_orientation_eq_sphereOrientation_iff (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    b.orientation = (sphereOrientation n).toFun x ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (x : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b (finCongr finrank_euclideanSpace_fin.symm j))) := by
  rw [sphereOrientation_toFun, Basis.orientation_eq_rayOfNeZero_iff, sphereForm_apply]

/-- Let `A'` be a linear equivalence between the tangent spaces of the sphere at `x` and `y`
which, read in the ambient space, is the restriction of a linear map `L` with `L x = y`.  Then
`A'` carries the standard orientation at `x` to the standard orientation at `y` exactly when
`L` has positive determinant. -/
theorem map_sphereOrientation_eq_iff (n : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (A' : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hxy : L (x : EuclideanSpace ℝ (Fin (n + 1))) = y)
    (hL : ∀ v, mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) y (A' v) =
      L (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x v)) :
    Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A'
        ((sphereOrientation n).toFun x) = (sphereOrientation n).toFun y ↔
      0 < LinearMap.det L := by
  classical
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [sphereOrientation_toFun, sphereOrientation_toFun, Orientation.map_rayOfNeZero_eq_iff A' b]
  have h1 : sphereForm n y (fun i => A' (b i)) = LinearMap.det L * sphereForm n x b := by
    rw [sphereForm_apply, sphereForm_apply, ← Basis.det_comp]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hxy]
    · simp [hL]
  have h2 : sphereForm n x b ≠ 0 :=
    AlternatingMap.apply_basis_ne_zero b (sphereForm n x) (sphereForm_ne_zero n x)
  rw [h1]
  have h3 : sphereForm n x b * (LinearMap.det L * sphereForm n x b) =
      LinearMap.det L * (sphereForm n x b) ^ 2 := by ring
  rw [h3]
  constructor
  · intro h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  · intro h
    exact mul_pos h (sq_pos_iff.2 h2)

/-- The restriction to the unit sphere of a linear isometry of `ℝⁿ⁺¹` preserves the standard
orientation of the sphere exactly when the isometry has positive determinant. -/
theorem preserves_sphereEquiv_iff (n : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereOrientation n).Preserves (sphereOrientation n) (sphereEquiv A) ↔
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hdiff : ∀ x, MDifferentiableAt (𝓡 n) (𝓡 n) (sphereEquiv A) x := fun x =>
    ((contMDiff_sphereEquiv (n := n) A) x).mdifferentiableAt (by simp)
  have hlin : ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (v : TangentSpace (𝓡 n) x),
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) (sphereEquiv A x)
          (mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x v) =
        A (mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) x v) := fun x v =>
    mvfderiv_coe_sphere_mfderiv_of_linear n
      (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (sphereEquiv A) (fun y => rfl) x (hdiff x) v
  rw [Orientation.preserves_iff]
  constructor
  · intro h
    let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨A', hA', hmap⟩ := h x₀
    exact (map_sphereOrientation_eq_iff n x₀ (sphereEquiv A x₀) A' A.toLinearEquiv rfl
      (fun v => by rw [hA']; exact hlin x₀ v)).1 hmap
  · intro h x
    have hinj : Function.Injective (mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x) := by
      intro v w hvw
      have h1 := hlin x v
      rw [hvw, hlin x w] at h1
      exact injective_mvfderiv_subtypeVal_sphere x (A.injective h1.symm)
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡 n) (𝓡 n) (sphereEquiv A) x
    let A₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofInjectiveEndo (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        hinj
    let A' : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) (sphereEquiv A x) := A₀
    refine ⟨A', fun v => rfl, ?_⟩
    exact (map_sphereOrientation_eq_iff n x (sphereEquiv A x) A' A.toLinearEquiv rfl
      (fun v => hlin x v)).2 h

/-- On a sphere of positive dimension every orientation is the standard one or its reverse. -/
theorem eq_sphereOrientation_or_eq_neg (n : ℕ) (hn : 1 ≤ n)
    (o : Orientation (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    o = sphereOrientation n ∨ o = -sphereOrientation n := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  exact Orientation.eq_or_eq_neg o (sphereOrientation n)

end Manifold

namespace Manifold

open Metric

/-- A linear equivalence from `ℝⁿ` to a tangent space of the sphere `Sⁿ` carries the orientation
of the standard basis of `ℝⁿ` to the standard orientation of the sphere exactly when the position
vector followed by the images in `ℝⁿ⁺¹` of the standard basis vectors has positive
determinant. -/
theorem map_basisFun_orientation_eq_sphereOrientation_iff (n : ℕ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) y)
    (hA : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    _root_.Orientation.reindex ℝ (TangentSpace (𝓡 n) y) (finCongr hA)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)) =
        (sphereOrientation n).toFun y ↔
      0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (y : EuclideanSpace ℝ (Fin (n + 1))) fun j : Fin n =>
          mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) y (A (EuclideanSpace.single j (1 : ℝ)))) := by
  rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex,
    basis_orientation_eq_sphereOrientation_iff]
  have hfam : ∀ j : Fin n, ((((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).map A).reindex
        (finCongr hA)) (finCongr finrank_euclideanSpace_fin.symm j) =
      A (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    simp [Basis.reindex_apply, Basis.map_apply]
  simp only [hfam]

end Manifold
