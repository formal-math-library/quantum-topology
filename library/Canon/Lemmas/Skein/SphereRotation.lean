/-
Paths of rotations of the 3-sphere.
-/
import Canon.Lemmas.Analysis.PlaneRotation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# Paths of rotations of the 3-sphere

## Main results

* `Skein.exists_rotation_path_pole`
* `Skein.det_pos_of_path`
* `Skein.preserves_sphereEquiv_of_det_pos`
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### Rotations of the 3-sphere -/

/-- The linear isometries at the end of a path of linear isometries starting at the identity
have positive determinant. -/
theorem det_pos_of_path {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2) (s : ℝ) :
    0 < LinearMap.det ((R s).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis with hb
  set d : ℝ → ℝ := fun u => LinearMap.det ((R u).toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) with hd
  have hcont : Continuous d := by
    have h1 : d = fun u => (LinearMap.toMatrix b b ((R u).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))).det := by
      funext u
      rw [LinearMap.det_toMatrix]
    rw [h1]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have h2 : Continuous fun u : ℝ => R u (b j) :=
      hRs.continuous.comp (continuous_id.prodMk continuous_const)
    have h3 : ∀ u : ℝ, LinearMap.toMatrix b b ((R u).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) i j = (R u (b j)) i := by
      intro u
      rw [LinearMap.toMatrix_apply]
      simp [hb]
    simp only [h3]
    exact (EuclideanSpace.proj i).continuous.comp h2
  have hne : ∀ u, d u ≠ 0 := fun u => (LinearEquiv.isUnit_det' (R u).toLinearEquiv).ne_zero
  have h0 : d 0 = 1 := by
    simp only [hd, hR0]
    exact LinearMap.det_id
  by_contra hcon
  have hneg : d s < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hne s)
  have hmem : (0 : ℝ) ∈ Set.uIcc (d 0) (d s) := by
    rw [h0, Set.mem_uIcc]
    exact Or.inr ⟨hneg.le, zero_le_one⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  exact hne t ht

/-- A linear isometry of `ℝ⁴` with positive determinant preserves every orientation of the
3-sphere. -/
theorem preserves_sphereEquiv_of_det_pos
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hA : 0 < LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) :
    o.Preserves o (Manifold.sphereEquiv A) := by
  have h := (Manifold.preserves_sphereEquiv_iff 3 A).2 hA
  rcases Manifold.eq_sphereOrientation_or_eq_neg 3 (by norm_num) o with rfl | rfl
  · exact h
  · exact fun x => Manifold.Orientation.PreservesAt.neg_neg (h x)

/-- Every point of the 3-sphere is carried to the pole by the end of a smooth path of linear
isometries of `ℝ⁴` starting at the identity. -/
theorem exists_rotation_path_pole (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)) ∧
      R 1 (p : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1 ∧
      ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2 := by
  have hN : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have hq : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  by_cases hpN : (p : EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 3 1
  · have h1 : (p : EuclideanSpace ℝ (Fin 4)) ≠ -EuclideanSpace.single 0 1 := by
      rw [hpN]
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp at this
    have h2 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠
        -EuclideanSpace.single 3 1 := by
      intro h
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      simp at this
    obtain ⟨R₁, hR₁0, hR₁1, hR₁s, -, -⟩ := InnerProductGeometry.exists_rotation_path hq hp h1
    obtain ⟨R₂, hR₂0, hR₂1, hR₂s, -, -⟩ := InnerProductGeometry.exists_rotation_path hN hq h2
    refine ⟨fun u => (R₁ u).trans (R₂ u), ?_, ?_, ?_⟩
    · show (R₁ 0).trans (R₂ 0) = _
      rw [hR₁0, hR₂0]
      rfl
    · show R₂ 1 (R₁ 1 (p : EuclideanSpace ℝ (Fin 4))) = _
      rw [hR₁1, hR₂1]
    · exact hR₂s.comp (contDiff_fst.prodMk hR₁s)
  · obtain ⟨R, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path hN hp hpN
    exact ⟨R, hR0, hR1, hRs⟩

end Skein
