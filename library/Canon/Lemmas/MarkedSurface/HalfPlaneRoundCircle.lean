import Canon.Lemmas.Manifold.HalfSpaceCurve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Round circles in the closed half-plane

The circle of radius one about the point `(a, 0)`, `1 ≤ a`, of the closed half-plane
`EuclideanHalfSpace 2 = {(x₀, x₁) | 0 ≤ x₀}`, as a map
`Manifold.HalfPlane.roundCircle a ha` from Mathlib's `Circle`. The map is smooth and its
differential is injective at every point. For `1 < a` the circle lies in the interior of the
half-plane; for `a = 1` it touches the boundary line at the origin, the image of `-1`.
-/

open scoped Manifold ContDiff

namespace Manifold.HalfPlane

/-- The closed half-plane is a Hausdorff space. -/
theorem t2Space : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The closed half-plane has a countable basis of open sets. -/
theorem secondCountableTopology : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The complex plane as the Euclidean plane, `1` and `i` going to the two vectors of the
standard basis. -/
noncomputable def planeEquiv : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The map `w ↦ w + a` from the complex plane to the Euclidean plane. -/
noncomputable def shift (a : ℝ) (w : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (w + a)

theorem shift_apply_zero (a : ℝ) (w : ℂ) : shift a w 0 = w.re + a := by
  simp [shift, planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

theorem shift_apply_one (a : ℝ) (w : ℂ) : shift a w 1 = w.im := by
  simp [shift, planeEquiv, Complex.orthonormalBasisOneI_repr_apply]

theorem hasFDerivAt_shift (a : ℝ) (w : ℂ) :
    HasFDerivAt (shift a) (planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) w :=
  (planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp w
    ((hasFDerivAt_id w).add_const (a : ℂ))

theorem contDiff_shift (a : ℝ) : ContDiff ℝ ∞ (shift a) :=
  (planeEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff.comp
    (contDiff_id.add contDiff_const)

/-- The point `z + a` of the plane, for `z` on the unit circle and `1 ≤ a`, lies in the closed
half-plane. -/
theorem shift_apply_zero_nonneg {a : ℝ} (ha : 1 ≤ a) (z : Circle) : 0 ≤ shift a (z : ℂ) 0 := by
  rw [shift_apply_zero]
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  linarith [(abs_le.1 h).1]

/-- The round circle of radius one about `(a, 0)`, `1 ≤ a`, in the closed half-plane, as a map
of the circle: `z ↦ z + a`. -/
noncomputable def roundCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) : EuclideanHalfSpace 2 :=
  ⟨shift a (z : ℂ), shift_apply_zero_nonneg ha z⟩

theorem val_roundCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    (roundCircle a ha z).val = shift a (z : ℂ) :=
  rfl

/-- The first coordinate of the point `z + a` of the round circle. -/
theorem val_roundCircle_zero (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    (roundCircle a ha z).val 0 = (z : ℂ).re + a :=
  shift_apply_zero a z

/-- For `1 < a` the round circle does not meet the boundary line of the half-plane. -/
theorem roundCircle_notMem_boundary {a : ℝ} (ha : 1 < a) (z : Circle) :
    roundCircle a ha.le z ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff, val_roundCircle_zero]
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  linarith [(abs_le.1 h).1]

/-- The round circle about `(1, 0)` meets the boundary line of the half-plane at the image of
`-1`. -/
theorem roundCircle_one_neg_one_mem_boundary :
    roundCircle 1 le_rfl (-1) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff, val_roundCircle_zero]
  simp

/-- The inclusion of the circle into the complex plane is smooth. -/
theorem contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  haveI := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ)

/-- The differential of the inclusion of the circle into the complex plane is injective. -/
theorem injective_mfderiv_circle_coe (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) := by
  have := finrank_real_complex_fact'
  convert! injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z

/-- The round circle, as a map into the Euclidean plane, is smooth. -/
theorem contMDiff_shift_comp_coe (a : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun z : Circle => shift a (z : ℂ)) :=
  (contDiff_shift a).contMDiff.comp contMDiff_circle_coe

/-- The round circle is a smooth map into the closed half-plane. -/
theorem contMDiff_roundCircle (a : ℝ) (ha : 1 ≤ a) :
    ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (roundCircle a ha) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_of_model_comp (contMDiff_shift_comp_coe a).contMDiffOn

/-- The differential of the round circle is injective at every point. -/
theorem injective_mfderiv_roundCircle (a : ℝ) (ha : 1 ≤ a) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z) := by
  have hval : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (roundCircle a ha z) :=
    (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := 1) _).mdifferentiableAt one_ne_zero
  have hx : MDifferentiableAt (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z :=
    (contMDiff_roundCircle a ha z).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    (contMDiff_circle_coe z).mdifferentiableAt (by simp)
  have hL := (hasFDerivAt_shift a (z : ℂ)).hasMFDerivAt
  have h1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ roundCircle a ha) z =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (roundCircle a ha z)).comp
        (mfderiv (𝓡 1) (𝓡∂ 2) (roundCircle a ha) z) :=
    mfderiv_comp z hval hx
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (shift a ∘ fun z : Circle => (z : ℂ)) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (shift a) (z : ℂ)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) :=
    mfderiv_comp z hL.mdifferentiableAt hc
  have h4 : ((𝓡∂ 2) ∘ roundCircle a ha) = (shift a ∘ fun z : Circle => (z : ℂ)) := rfl
  intro v w hvw
  have h5 : (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ roundCircle a ha) z) v =
      (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 2) ∘ roundCircle a ha) z) w := by
    rw [h1]
    exact congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (roundCircle a ha z))
      hvw
  rw [h4, h2, hL.mfderiv] at h5
  exact injective_mfderiv_circle_coe z (planeEquiv.injective h5)

end Manifold.HalfPlane
