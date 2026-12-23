import Canon.Other.Proofs.Lemmas.Knot.Framing.LinkingZero
import Canon.Other.Proofs.Lemmas.Knot.Tube.Lift
import Canon.Other.Proofs.Manifold.LensSpace.Orientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A smooth tube in space as a tube in the sphere

A smooth, injective, orientation-preserving map of the open solid torus to space restricts to an
orientation-preserving tube in the sphere. It is Seifert framed when its longitude has linking
number zero with its core.

## Main results

* `Canon.SolidTorus.isTubeLift_comp_circlePlane`
* `Canon.Knot.isSeifertFramed_spaceTube`
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon

variable {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Function.Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)

include hτ hi ho in
/-- A smooth, injective, orientation-preserving map of the solid torus to space is a tube in the
coordinates of the cylinder. -/
theorem SolidTorus.isTubeLift_comp_circlePlane : IsTubeLift (τ ∘ circlePlane) := by
  have hd : ContDiff ℝ ∞ (τ ∘ circlePlane) := (hτ.comp contMDiff_circlePlane).contDiff
  refine ⟨hd, fun u u' => hi.eq_iff, fun u => ?_⟩
  let e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun u => (u 0, ⟨u 1, u 2⟩)
      map_add' := fun a b => Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      map_smul' := fun c a => Prod.ext (by simp) (Complex.ext (by simp) (by simp)) }
  have hc : circlePlane = SolidTorus.cover ∘ e := funext fun u => by
    simp [circlePlane_apply, SolidTorus.cover, e]
  have he : PreservesOrientation e.toLinearMap (euclideanOrientation 3)
      SolidTorus.coverOrientation := by
    have h3 : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [SolidTorus.finrank_cover, finrank_euclideanSpace_fin]
    rw [SolidTorus.coverOrientation, euclideanOrientation, Basis.orientation, Basis.orientation,
      preservesOrientation_rayOfNeZero_iff _ _ h3
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm)),
      Basis.det_self, one_mul, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, frameMap, SolidTorus.coverBasis, e]
  have key : (fderiv ℝ (τ ∘ circlePlane) u).toLinearMap =
      (differential ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (circlePlane u)).toLinearMap ∘ₗ
        (differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (e u)).toLinearMap ∘ₗ
          e.toLinearMap := by
    rw [← mfderiv_eq_fderiv, hc, ← Function.comp_assoc,
      mfderiv_comp u ((hτ.comp SolidTorus.contMDiff_cover).mdifferentiableAt (by simp))
        e.hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
      mfderiv_comp (e u) (hτ.mdifferentiableAt (by simp))
        (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)),
      e.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  show 0 < LinearMap.det (fderiv ℝ (τ ∘ circlePlane) u).toLinearMap
  rw [← preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3), key]
  exact (he.comp (SolidTorus.preserves_orientation_cover (e u))).comp
    (by rw [show circlePlane u = SolidTorus.cover (e u) from congrFun hc u]; exact ho _)

/-- A map of the solid torus to space, restricted to the closed solid torus and read in the
sphere. -/
def spaceTube (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (p : SolidTorus) : SphereThree :=
  toSphereThree (τ (p.1, p.2))

include hτ hi ho in
/-- The restricted map is a tube which preserves orientation. -/
theorem isTube_spaceTube :
    IsTube (spaceTube τ) ∧ IsOrientationPreservingTube (spaceTube τ) := by
  have h := SolidTorus.isTubeLift_comp_circlePlane hτ hi ho
  have e : (fun p : SolidTorus => tubeMap (τ ∘ circlePlane) (p.1, p.2)) = spaceTube τ :=
    funext fun p => congrArg (toSphereThree ∘ τ) (circlePlane_arg _)
  exact e ▸ ⟨h.isTube, h.isOrientationPreservingTube⟩

namespace Knot

variable (K : Knot) (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)

include hcore in
/-- The core of the restricted tube is the knot. -/
theorem tubeCore_spaceTube : tubeCore (spaceTube τ) = K.1.sphereImage := by
  show range _ = toSphereThree '' K.1.image
  rw [← hcore, ← range_comp]
  rfl

include hτ hi ho hcore in
/-- The restricted tube is Seifert framed when its longitude has linking number zero with the
knot. -/
theorem isSeifertFramed_spaceTube
    (h0 : ∀ i, gaussLinkingIntegral (K.1.curve i)
      (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = 0) : IsSeifertFramed (spaceTube τ) := by
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hc : ContDiff ℝ ∞ fun t : ℝ => τ (Circle.exp (2 * Real.pi * t), 1) :=
    ((hτ.comp SolidTorus.contMDiff_cover).contDiff.comp
      ((contDiff_const.mul contDiff_id).prodMk contDiff_const) :
        ContDiff ℝ ∞ ((τ ∘ SolidTorus.cover) ∘ fun t : ℝ => (2 * Real.pi * t, (1 : ℂ))))
  refine K.isSeifertFramed_of_gaussLinkingIntegral_eq_zero (isTube_spaceTube hτ hi ho).1
    (K.tubeCore_spaceTube hcore) i
    { contDiff_left := hc.of_le (by simp)
      contDiff_right := (K.1.smooth i).of_le (by simp)
      periodic_left := fun t => by simp [mul_add, Circle.exp_add]
      periodic_right := K.1.periodic i
      apply_ne := fun s t e => by
        have ht : K.1.curve i t ∈ K.1.image := mem_iUnion.2 ⟨i, t, rfl⟩
        rw [← hcore, ← e] at ht
        obtain ⟨z, hz⟩ := ht
        exact zero_ne_one (congrArg Prod.snd (hi hz)) }
    (fun t => ?_) (h0 i)
  simp [IsTube.longitudeLoop, IsTube.torusToCompl, spaceTube, SolidTorus.boundaryMap]

end Knot

end Canon

end
