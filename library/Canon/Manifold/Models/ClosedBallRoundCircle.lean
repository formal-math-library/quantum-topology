import Canon.Lemmas.MarkedSurface.HalfPlaneRoundCircle
import Canon.Manifold.Models.ClosedBall

/-!
# Round circles in the closed unit disc

The circle of radius `|r| ≤ 1` about the centre of the closed unit disc, as a map
`Manifold.ClosedBall.roundCircle r hr` from Mathlib's `Circle` to the closed unit disc
`Manifold.ClosedBall 2`, a surface with boundary. The map is smooth, and for `r ≠ 0` its
differential is injective at every point. For `|r| < 1` the circle lies in the interior of the
disc, and for `r = 1` it is the boundary circle.
-/

open scoped Manifold ContDiff

namespace Manifold.ClosedBall

/-- The complex plane as the Euclidean plane, `1` and `i` going to the two vectors of the
standard basis. -/
noncomputable def planeEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- The point `r z` of the plane, for `z` on the unit circle and `|r| ≤ 1`, lies in the closed
unit disc. -/
theorem norm_smul_planeEquiv_le {r : ℝ} (hr : |r| ≤ 1) (z : Circle) :
    ‖r • planeEquiv (z : ℂ)‖ ≤ 1 := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs]
  exact hr

/-- The round circle of radius `|r| ≤ 1` about the centre of the closed unit disc, as a map of
the circle: `z ↦ r z`. -/
noncomputable def roundCircle (r : ℝ) (hr : |r| ≤ 1) (z : Circle) : ClosedBall 2 :=
  mk (r • planeEquiv (z : ℂ)) (norm_smul_planeEquiv_le hr z)

theorem val_roundCircle (r : ℝ) (hr : |r| ≤ 1) (z : Circle) :
    (roundCircle r hr z).val = r • planeEquiv (z : ℂ) :=
  rfl

/-- The points of the round circle of radius `|r|` are at distance `|r|` from the centre. -/
theorem norm_val_roundCircle (r : ℝ) (hr : |r| ≤ 1) (z : Circle) :
    ‖(roundCircle r hr z).val‖ = |r| := by
  rw [val_roundCircle, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
    Real.norm_eq_abs]

/-- The linear map `w ↦ r w` from the complex plane to the Euclidean plane. -/
noncomputable def scaleMap (r : ℝ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  r • (planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap

theorem scaleMap_apply (r : ℝ) (w : ℂ) : scaleMap r w = r • planeEquiv w :=
  rfl

theorem injective_scaleMap {r : ℝ} (hr : r ≠ 0) : Function.Injective (scaleMap r) := by
  intro v w h
  rw [scaleMap_apply, scaleMap_apply] at h
  exact planeEquiv.injective (smul_right_injective _ hr h)

/-- The round circle, as a map into the Euclidean plane, is smooth. -/
theorem contMDiff_scaleMap_comp_coe (r : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun z : Circle => scaleMap r (z : ℂ)) :=
  (scaleMap r).contDiff.contMDiff.comp HalfPlane.contMDiff_circle_coe

/-- The round circle is a smooth map into the closed unit disc. -/
theorem contMDiff_roundCircle (r : ℝ) (hr : |r| ≤ 1) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (roundCircle r hr) :=
  contMDiff_mk (m := ⊤) (contMDiff_scaleMap_comp_coe r) (norm_smul_planeEquiv_le hr)

/-- The differential of the round circle of non-zero radius is injective at every point. -/
theorem injective_mfderiv_roundCircle {r : ℝ} (hr : |r| ≤ 1) (hr0 : r ≠ 0) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle r hr) z) := by
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2)) (roundCircle r hr z) :=
    (contMDiff_val _).mdifferentiableAt (by simp)
  have hx : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (roundCircle r hr) z :=
    (contMDiff_roundCircle r hr z).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    (HalfPlane.contMDiff_circle_coe z).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (scaleMap r) (z : ℂ) :=
    (scaleMap r).mdifferentiableAt
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (val ∘ roundCircle r hr) z =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) val (roundCircle r hr z)).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle r hr) z) :=
    mfderiv_comp z hval hx
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (scaleMap r ∘ fun z : Circle => (z : ℂ)) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (scaleMap r) (z : ℂ)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    mfderiv_comp z hL hc
  have h3 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (scaleMap r) (z : ℂ) = scaleMap r :=
    (scaleMap r).mfderiv_eq
  have h4 : (val ∘ roundCircle r hr) = (scaleMap r ∘ fun z : Circle => (z : ℂ)) := rfl
  intro v w hvw
  have h5 : (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (val ∘ roundCircle r hr) z) v =
      (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (val ∘ roundCircle r hr) z) w := by
    rw [h1]
    exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) val (roundCircle r hr z)) hvw
  rw [h4, h2, h3] at h5
  exact HalfPlane.injective_mfderiv_circle_coe z (injective_scaleMap hr0 h5)

/-- Every point of the boundary circle of the disc is a point of the round circle of radius
one. -/
theorem exists_roundCircle_one_eq (p : ClosedBall 2) (hp : ‖p.val‖ = 1) :
    ∃ z : Circle, roundCircle 1 (by simp) z = p := by
  have hz : ‖planeEquiv.symm p.val‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hp]
  have hmem : planeEquiv.symm p.val ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 hz
  obtain ⟨z, hzc⟩ : ∃ z : Circle, (z : ℂ) = planeEquiv.symm p.val := ⟨⟨_, hmem⟩, rfl⟩
  refine ⟨z, ext ?_⟩
  rw [val_roundCircle, one_smul, hzc]
  exact planeEquiv.apply_symm_apply p.val

end Manifold.ClosedBall
