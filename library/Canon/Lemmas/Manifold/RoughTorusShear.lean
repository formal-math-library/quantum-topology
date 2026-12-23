/-
A shear of the flat torus that is continuously differentiable and not smooth.
-/
import Canon.Lemmas.Knot.NonSmoothCurve
import Canon.Lemmas.Manifold.TorusShear

/-!
# A `C¹` shear of the flat torus

The shear of the torus `ℝ² / ℤ²` that adds `c sin (2 π y) |sin (2 π y)|` to the first coordinate,
where `y` is the second one, is of class `C¹`, has a shear of the same kind as its inverse and
preserves the orientation.  For `c = 1` it is not smooth.

## Main definitions and results

* `Manifold.FlatTorus.roughShear c`: the shear, a homeomorphism of the torus.
* `Manifold.FlatTorus.contMDiff_one_roughShearFun`, `Manifold.FlatTorus.preserves_roughShear`: it is
  continuously differentiable and preserves the orientation.
* `Manifold.FlatTorus.not_contMDiff_roughShear`: it is not smooth for `c = 1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

/-- The shear of the plane that adds `c sin (2 π y) |sin (2 π y)|` to the first coordinate, where
`y` is the second one. -/
def roughPlaneShear (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + (c * Knot.roughHeight (2 * Real.pi * x 1)) • EuclideanSpace.single 0 (1 : ℝ)

/-- The shear keeps the second coordinate. -/
theorem roughPlaneShear_apply_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    roughPlaneShear c x 1 = x 1 := by
  simp [roughPlaneShear]

/-- The parameters of the shears add up. -/
theorem roughPlaneShear_roughPlaneShear (c c' : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    roughPlaneShear c (roughPlaneShear c' x) = roughPlaneShear (c + c') x := by
  rw [roughPlaneShear, roughPlaneShear_apply_one, roughPlaneShear, roughPlaneShear, add_assoc,
    ← add_smul]
  congr 2
  ring

/-- The derivative of the shear is a linear shear. -/
theorem hasFDerivAt_roughPlaneShear (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (roughPlaneShear c)
      (linearShear 0 (c * deriv Knot.roughHeight (2 * Real.pi * x 1) * (2 * Real.pi))) x := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => 2 * Real.pi * x 1)
      ((2 * Real.pi) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul _
  have h2 := (((Knot.hasDerivAt_roughHeight (2 * Real.pi * x 1)).differentiableAt.hasDerivAt
    |>.comp_hasFDerivAt x h1).const_mul c).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [smul_smul, smul_smul] at h2
  exact (hasFDerivAt_id x).add h2

/-- The shear of the plane is continuously differentiable. -/
theorem contDiff_one_roughPlaneShear (c : ℝ) : ContDiff ℝ 1 (roughPlaneShear c) :=
  contDiff_id.add ((contDiff_const.mul (Knot.contDiff_one_roughHeight.comp
    (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)))).smul contDiff_const)

/-- The shear of the torus covered by the shear of the plane. -/
def roughShearFun (c : ℝ) (q : FlatTorus 2) : FlatTorus 2 :=
  proj (roughPlaneShear c (lift q))

/-- The shear of the plane covers the shear of the torus. -/
theorem roughShearFun_proj (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    roughShearFun c (proj x) = proj (roughPlaneShear c x) := by
  obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 (proj_lift (proj x)) 1
  have hs : Knot.roughHeight (2 * Real.pi * x 1) =
      Knot.roughHeight (2 * Real.pi * lift (proj x) 1) := by
    have h : Real.sin (2 * Real.pi * x 1) = Real.sin (2 * Real.pi * lift (proj x) 1) := by
      rw [← Real.sin_add_int_mul_two_pi (2 * Real.pi * lift (proj x) 1) k, ← hk]
      congr 1
      ring
    rw [Knot.roughHeight, Knot.roughHeight, h]
  refine (congrArg proj (?_ : roughPlaneShear c (lift (proj x)) = lift (proj x) +
    (roughPlaneShear c x - x))).trans ?_
  · rw [roughPlaneShear, roughPlaneShear, hs, add_sub_cancel_left]
  · rw [proj_add, proj_lift, ← proj_add, add_sub_cancel]

/-- The parameters of the shears of the torus add up. -/
theorem roughShearFun_roughShearFun (c c' : ℝ) (q : FlatTorus 2) :
    roughShearFun c (roughShearFun c' q) = roughShearFun (c + c') q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [roughShearFun_proj, roughShearFun_proj, roughShearFun_proj, roughPlaneShear_roughPlaneShear]

/-- The shear of the torus with parameter zero is the identity. -/
theorem roughShearFun_zero (q : FlatTorus 2) : roughShearFun 0 q = q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  rw [roughShearFun_proj, roughPlaneShear, zero_mul, zero_smul, add_zero]

/-- The shears of the torus are continuously differentiable. -/
theorem contMDiff_one_roughShearFun (c : ℝ) :
    ContMDiff (𝓡 2) (𝓡 2) 1 (roughShearFun c) := fun q => by
  obtain ⟨x, rfl⟩ := proj_surjective q
  refine contMDiffAt_of_comp_isLocalDiffeomorphAt (isLocalDiffeomorph_proj 1 x) ?_
  rw [show roughShearFun c ∘ proj = proj ∘ roughPlaneShear c from funext (roughShearFun_proj c)]
  exact (contMDiff_proj 1).contMDiffAt.comp _ (contDiff_one_roughPlaneShear c).contMDiff.contMDiffAt

/-- The `C¹` shear of the torus that adds `c sin (2 π y) |sin (2 π y)|` to the first coordinate,
where `y` is the second one. -/
def roughShear (c : ℝ) : Diffeomorph (𝓡 2) (𝓡 2) (FlatTorus 2) (FlatTorus 2) 1 where
  toFun := roughShearFun c
  invFun := roughShearFun (-c)
  left_inv q := by rw [roughShearFun_roughShearFun, neg_add_cancel, roughShearFun_zero]
  right_inv q := by rw [roughShearFun_roughShearFun, add_neg_cancel, roughShearFun_zero]
  contMDiff_toFun := contMDiff_one_roughShearFun c
  contMDiff_invFun := contMDiff_one_roughShearFun (-c)

/-- The shears of the torus preserve the orientation. -/
theorem preserves_roughShear (c : ℝ) :
    (orientation 2).Preserves (orientation 2) (roughShear c) := fun q => by
  obtain ⟨x, rfl⟩ := proj_surjective q
  exact Orientation.preservesAt_of_det_mfderiv_pos (orientation_toFun (proj x) 0)
    (orientation_toFun (roughShear c (proj x)) 0)
    (mfderiv_eq_of_forall_proj (roughShearFun_proj c) (hasFDerivAt_roughPlaneShear c x)
      ((roughShear c).mdifferentiable one_ne_zero _)) (by
        rw [det_linearShear]
        exact one_pos)

/-- The shear with parameter one is not smooth. -/
theorem not_contMDiff_roughShear : ¬ ContMDiff (𝓡 2) (𝓡 2) ∞ (roughShear 1) := fun h => by
  have h1 : ContMDiff (𝓡 2) (𝓡 2) ∞ (proj ∘ roughPlaneShear 1) := by
    rw [← show roughShear 1 ∘ proj = proj ∘ roughPlaneShear 1 from funext (roughShearFun_proj 1)]
    exact h.comp (contMDiff_proj ∞)
  have h2 : ContDiff ℝ ∞ (roughPlaneShear 1) := contMDiff_iff_contDiff.1 fun x => by
    have hj := isLocalDiffeomorph_proj (d := 2) ∞ (roughPlaneShear 1 x)
    refine (ContMDiffAt.comp x hj.localInverse_contMDiffAt (h1 x)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_one_roughPlaneShear 1).continuous.continuousAt
      (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)] with y hy
    exact (hj.localInverse_left_inv hy).symm
  have h3 : ContDiff ℝ ∞ fun t : ℝ =>
      ((2 * Real.pi)⁻¹ * t) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    (contDiff_const.mul contDiff_id).smul contDiff_const
  have h4 : (fun t : ℝ => roughPlaneShear 1
      (((2 * Real.pi)⁻¹ * t) • EuclideanSpace.single 1 (1 : ℝ)) 0) = Knot.roughHeight :=
    funext fun t => by
      simp [roughPlaneShear, -mul_inv_rev]
  exact Knot.not_contDiff_two_roughHeight
    ((h4 ▸ contDiff_euclidean.1 (h2.comp h3) 0).of_le (WithTop.coe_le_coe.2 le_top))

end Manifold.FlatTorus
