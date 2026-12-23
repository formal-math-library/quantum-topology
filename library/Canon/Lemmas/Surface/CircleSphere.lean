/-
The counterclockwise circle and the unit circle of the plane as a sphere.
-/
import Canon.Surface.Torus
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.CircleTangentLoop
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The circle of complex numbers and the unit circle of the plane

Mathlib's `Circle` is the unit circle of `ℂ`; the sphere `S¹` is the unit circle of the plane
`EuclideanSpace ℝ (Fin 2)`.  The map `Manifold.circlePoint : z ↦ (Re z, Im z)` identifies them.
This file shows that it carries the counterclockwise orientation `Surface.circleOrientation` to
the standard orientation `Manifold.sphereOrientation 1` of the sphere, the one of the boundary
of the unit disc with the outward normal first.

* `Surface.contMDiff_circlePoint`: the identification is continuously differentiable.
* `Surface.mfderiv_circlePoint_circleTangent`: its differential sends the positive tangent
  vector of the circle to the counterclockwise unit velocity of the sphere.
* `Surface.preserves_circlePoint`: it preserves orientation.
* `Surface.preserves_prodMap_circlePoint`: the product of two copies of it carries the standard
  orientation of the torus to the product of the standard orientations of two spheres `S¹`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-- The map `z ↦ (Re z, Im z)` from the circle of complex numbers to the unit circle of the
plane is continuously differentiable. -/
theorem contMDiff_circlePoint : ContMDiff (𝓡 1) (𝓡 1) 1 Manifold.circlePoint := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp
      (Manifold.contMDiff_circle_coe (n := 1))
  have hmem : ∀ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact Circle.norm_coe z
  have h2 := h1.codRestrict_sphere (n := 1) hmem
  have heq : Manifold.circlePoint = Set.codRestrict
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) _ hmem := by
    funext z
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Manifold.circlePoint, Complex.orthonormalBasisOneI_repr_apply]
  rw [heq]
  exact h2

/-- The differential of `z ↦ (Re z, Im z)` sends the positive tangent vector `circleTangent x`
of the circle to the velocity at `(Re x, Im x)` of the unit circle of the plane run through
counterclockwise at unit speed. -/
theorem mfderiv_circlePoint_circleTangent (x : Circle) :
    mfderiv (𝓡 1) (𝓡 1) Manifold.circlePoint x (circleTangent x) = Manifold.circleVelocity x := by
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => x * Circle.exp t) 0 :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := 1) (a := x)).comp
      (contMDiff_circleExp (m := 1))).mdifferentiableAt one_ne_zero
  have hx : (fun t : ℝ => x * Circle.exp t) 0 = x := by simp
  have hg : MDifferentiableAt (𝓡 1) (𝓡 1) Manifold.circlePoint x :=
    contMDiff_circlePoint.mdifferentiableAt one_ne_zero
  have hcomp := mfderiv_comp_of_eq hg hcurve hx
  have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L (1 : ℝ)) hcomp
  let F : Circle → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun y =>
    mfderiv (𝓡 1) (𝓡 1) Manifold.circlePoint y
  have hx' : x * Circle.exp 0 = x := by simp
  have h4 : F (x * Circle.exp 0) = F x := congrArg F hx'
  have h5 := congrArg
    (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => L (circleTangent x)) h4
  exact h5.symm.trans h3.symm

/-- The identification `z ↦ (Re z, Im z)` of the circle of complex numbers with the unit circle
of the plane carries the counterclockwise orientation to the standard orientation of the
sphere `S¹`, that of the boundary of the unit disc with the outward normal first. -/
theorem preserves_circlePoint :
    circleOrientation.Preserves (Manifold.sphereOrientation 1) Manifold.circlePoint := by
  intro x
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  obtain ⟨b₀, hb₀, hb₀v⟩ := Manifold.isOrientedFrame_circleVelocity x
  have hvel : ∀ i, b₀ i = Manifold.circleVelocity x := fun i =>
    (Bundle.TotalSpace.mk_inj.1 (hb₀v i)).symm
  refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn (circleFrame x)
    (b₀.reindex (finCongr hn)) rfl ?_ ?_
  · rw [← hb₀]
    congr 1
    ext i
    simp
  · rw [Manifold.basis_det_fin_one (b₀.reindex (finCongr hn)) 1 _ ?_]
    · exact one_pos
    · rw [circleFrame_apply, mfderiv_circlePoint_circleTangent, one_smul, Basis.reindex_apply,
        hvel]

/-- The identification `(z, w) ↦ ((Re z, Im z), (Re w, Im w))` of the torus with the product of
two unit circles of the plane carries the standard orientation of the torus to the product of
the standard orientations of the two spheres `S¹`. -/
theorem preserves_prodMap_circlePoint :
    torusOrientation.Preserves
      ((Manifold.sphereOrientation 1).prod (Manifold.sphereOrientation 1))
      (Prod.map Manifold.circlePoint Manifold.circlePoint) := fun p =>
  Manifold.Orientation.PreservesAt.prodMap (preserves_circlePoint p.1) (preserves_circlePoint p.2)
    (contMDiff_circlePoint.mdifferentiableAt one_ne_zero)
    (contMDiff_circlePoint.mdifferentiableAt one_ne_zero)

end Surface
