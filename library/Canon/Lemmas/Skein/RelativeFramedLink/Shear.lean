/-
The shear of the closed half-plane.
-/
import Canon.Lemmas.Skein.RelativeFramedLink.Arch

/-!
# The shear of the closed half-plane

The shear `(x, y) ↦ (x, y + σ x)` is a diffeomorphism of the closed half-plane
`EuclideanHalfSpace 2` which fixes every point of the boundary line `x = 0`.  Its differential is
the linear shear of the plane at every point.  For `σ = 1` it carries the directions
perpendicular to the boundary line for the flat metric to the directions perpendicular to it for
the sheared metric `Skein.Arch.shearMetric`.

## Main definitions and results

* `Skein.Arch.shearDiffeo σ`: the shear, as a diffeomorphism of the half-plane.
* `Skein.Arch.shearDiffeo_val`: its formula in coordinates.
* `Skein.Arch.shearDiffeo_apply_of_mem_boundary`: it fixes the boundary points.
* `Skein.Arch.mfderiv_shearDiffeo`: its differential is the linear shear.
* `Skein.Arch.shearMetric_inner_mfderiv_shearDiffeo`,
  `Skein.Arch.flatMetric_inner_mfderiv_shearDiffeo`: the shears with `σ = 1` and `σ = -1` exchange
  the perpendiculars to the boundary line of the flat and of the sheared metric.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.Arch

open Skein.HalfPlaneBand

/-- The linear shear `(x, y) ↦ (x, y + σ x)` of the plane. -/
def shearLin (σ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  planeMap (EuclideanSpace.proj 0) (EuclideanSpace.proj 1 + σ • EuclideanSpace.proj 0)

theorem shearLin_apply_zero (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : shearLin σ v 0 = v 0 := rfl

theorem shearLin_apply_one (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    shearLin σ v 1 = v 1 + σ * v 0 := rfl

/-- The shear `(x, y) ↦ (x, y + σ x)` as a map from the plane to the closed half-plane. -/
def shearPt (σ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  pt (v 0) (v 1 + σ * v 0)

theorem shearPt_val (σ : ℝ) (x : EuclideanHalfSpace 2) :
    (shearPt σ x.val).val = !₂[x.val 0, x.val 1 + σ * x.val 0] := by
  rw [shearPt, pt_val, max_eq_left x.property]

theorem contMDiff_shearPt (σ : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : EuclideanHalfSpace 2 => shearPt σ x.val := by
  have hx : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => v 1 + σ * v 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add (contDiff_const.mul hx)
  have h := contMDiffOn_pt (T := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}) hx.contDiffOn
    hy.contDiffOn fun v hv => hv
  exact h.comp_contMDiff (ModelWithCorners.contMDiff (I := 𝓡∂ 2)) fun x => x.property

/-- The shear `(x, y) ↦ (x, y + σ x)` of the closed half-plane, a diffeomorphism which fixes the
points of the boundary line. -/
def shearDiffeo (σ : ℝ) : EuclideanHalfSpace 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 where
  toFun x := shearPt σ x.val
  invFun x := shearPt (-σ) x.val
  left_inv x := by
    apply EuclideanHalfSpace.ext
    rw [shearPt_val, shearPt_val]
    ext i
    fin_cases i
    · rfl
    · show x.val 1 + σ * x.val 0 + -σ * x.val 0 = x.val 1
      ring
  right_inv x := by
    apply EuclideanHalfSpace.ext
    rw [shearPt_val, shearPt_val]
    ext i
    fin_cases i
    · rfl
    · show x.val 1 + -σ * x.val 0 + σ * x.val 0 = x.val 1
      ring
  contMDiff_toFun := contMDiff_shearPt σ
  contMDiff_invFun := contMDiff_shearPt (-σ)

/-- The shear in coordinates. -/
theorem shearDiffeo_val (σ : ℝ) (x : EuclideanHalfSpace 2) :
    (shearDiffeo σ x).val = !₂[x.val 0, x.val 1 + σ * x.val 0] :=
  shearPt_val σ x

/-- The shear fixes the points of the boundary line. -/
theorem shearDiffeo_apply_of_mem_boundary (σ : ℝ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) : shearDiffeo σ x = x := by
  have hpt : x = pt (x.val 0) (x.val 1) := by
    apply EuclideanHalfSpace.ext
    rw [pt_val, max_eq_left x.property]
    ext i
    fin_cases i <;> rfl
  rw [hpt] at hx
  have h0 : x.val 0 = 0 := le_antisymm (pt_mem_boundary_iff.1 hx) x.property
  apply EuclideanHalfSpace.ext
  rw [shearDiffeo_val, h0]
  ext i
  fin_cases i
  · exact h0.symm
  · show x.val 1 + σ * 0 = x.val 1
    ring

/-- The differential of the shear of the half-plane is the linear shear. -/
theorem mfderiv_shearDiffeo (σ : ℝ) (x : EuclideanHalfSpace 2) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo σ) x = shearLin σ := by
  have hx : HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0}
      x.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivWithinAt
  have hy : HasFDerivWithinAt (fun v : EuclideanSpace ℝ (Fin 2) => v 1 + σ * v 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) + σ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} x.val :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivWithinAt.add (hx.const_mul σ)
  have h := hasMFDerivWithinAt_pt (T := {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
    (p := x.val) x.property hx hy fun v hv => hv
  have h2 : HasMFDerivWithinAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) univ x
      (ContinuousLinearMap.id ℝ _) :=
    (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2)).hasMFDerivWithinAt
  have h3 := HasMFDerivWithinAt.comp x h h2 fun y _ => y.property
  rw [hasMFDerivWithinAt_univ] at h3
  exact h3.mfderiv

/-- The differential of the shear of the half-plane on a tangent vector. -/
theorem mfderiv_shearDiffeo_apply (σ : ℝ) (x : EuclideanHalfSpace 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo σ) x v = shearLin σ v :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
    (mfderiv_shearDiffeo σ x)

/-- The shear `(x, y) ↦ (x, y - σ x)` undoes the shear `(x, y) ↦ (x, y + σ x)`. -/
theorem shearDiffeo_neg_apply_shearDiffeo (σ : ℝ) (x : EuclideanHalfSpace 2) :
    shearDiffeo (-σ) (shearDiffeo σ x) = x :=
  (shearDiffeo σ).toEquiv.symm_apply_apply x

/-- The product of the shear with the identity of the line, in coordinates. -/
theorem map_shearDiffeo_id (σ : ℝ) (q : EuclideanHalfSpace 2 × ℝ) :
    Prod.map (shearDiffeo σ) id q = (pt (q.1.val 0) (q.1.val 1 + σ * q.1.val 0), q.2) :=
  rfl

/-- The shear `(x, y) ↦ (x, y + x)` carries the vectors perpendicular to the boundary line for
the flat metric to vectors perpendicular to the boundary line for the sheared metric. -/
theorem shearMetric_inner_mfderiv_shearDiffeo {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x, flatMetric.inner x v w = 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x) :
    shearMetric.inner x (mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo 1) x v) w = 0 := by
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  have hv1 : v 1 = 0 := by
    have := hv (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ((mem_boundaryTangentSpace_iff hx _).2 rfl)
    rw [flatMetric_inner] at this
    simpa using this
  rw [mfderiv_shearDiffeo_apply, shearMetric_inner, shearLin_apply_zero, shearLin_apply_one, hw0,
    hv1]
  ring

/-- The shear `(x, y) ↦ (x, y - x)` carries the vectors perpendicular to the boundary line for
the sheared metric to vectors perpendicular to the boundary line for the flat metric. -/
theorem flatMetric_inner_mfderiv_shearDiffeo {x : EuclideanHalfSpace 2}
    (hx : x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x, shearMetric.inner x v w = 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x) :
    flatMetric.inner x (mfderiv (𝓡∂ 2) (𝓡∂ 2) (shearDiffeo (-1)) x v) w = 0 := by
  have hw0 : w 0 = 0 := (mem_boundaryTangentSpace_iff hx w).1 hw
  have hv1 : v 1 = v 0 := by
    have := hv (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) ((mem_boundaryTangentSpace_iff hx _).2 rfl)
    rw [shearMetric_inner] at this
    have h2 : v 1 - v 0 = 0 := by simpa using this
    linarith
  rw [mfderiv_shearDiffeo_apply, flatMetric_inner, shearLin_apply_zero, shearLin_apply_one, hw0,
    hv1]
  ring

end Skein.Arch
