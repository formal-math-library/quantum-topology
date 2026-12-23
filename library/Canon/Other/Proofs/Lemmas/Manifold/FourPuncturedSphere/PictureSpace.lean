import Canon.Other.Proofs.Lemmas.Manifold.Plane.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Canon.Other.Proofs.Skein.Thickening

/-!
# Space as the complex plane times a line

A point of the plane and a height give a point of space, and this identification carries the
orientation of the plane followed by that of the line to the standard one. A map of the thickened
open subset of the plane into space preserves orientation when its horizontal and vertical parts
do.

## Main definitions

* `Canon.FourPuncturedSphere.pictureEquiv`: the identification.
-/

noncomputable section

open Module Set
open scoped Manifold Topology ContDiff

namespace Canon.FourPuncturedSphere

/-- The plane times the line as space. -/
def pictureEquiv : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofBijective
    (((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
      ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) <| by
    refine ⟨fun v w h => ?_, fun p => ⟨(⟨p 0, p 1⟩, p 2), ?_⟩⟩
    · have h0 := congrArg (fun u => u 0) h
      have h1 := congrArg (fun u => u 1) h
      have h2 := congrArg (fun u => u 2) h
      simp at h0 h1 h2
      exact Prod.ext (Complex.ext h0 h1) h2
    · ext i; fin_cases i <;> simp).toContinuousLinearEquiv

/-- The coordinates of a point of the picture. -/
@[simp] theorem pictureEquiv_apply (v : ℂ × ℝ) : pictureEquiv v = !₂[v.1.re, v.1.im, v.2] := by
  ext i
  fin_cases i <;> simp [pictureEquiv, LinearEquiv.coe_toContinuousLinearEquiv']

/-- The inverse identification gives the horizontal point and the height. -/
@[simp] theorem pictureEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    pictureEquiv.symm p = (planeCoord p, p 2) :=
  pictureEquiv.symm_apply_eq.2 (by ext i; fin_cases i <;> simp [planeCoord_apply])

/-- The identification carries the product orientation to the standard one. -/
theorem preservesOrientation_pictureEquiv :
    PreservesOrientation (pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap
      (prodOrientation
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
        realOrientation)
      (euclideanOrientation 3) := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ (ℂ × ℝ) := by
    rw [finrank_euclideanSpace_fin, finrank_prod, Complex.finrank_real_complex, finrank_self]
  refine preservesOrientation_of_isPositiveFrame pictureEquiv.bijective
    (v := prodFrame (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm))
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)))
    ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (.inl ⟨isPositiveFrame_orientation_self _,
      isPositiveFrame_orientation_self _⟩)) h ?_
  refine (Basis.isPositiveFrame_orientation _).2 ?_
  rw [Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, frameMap, prodFrame, prodFrameEquiv, finSumFinEquiv, Fin.addCases,
    Fin.cast, Fin.castLT]

variable {U : TopologicalSpace.Opens ℂ} {φ : ℂ → ℂ} {h : ℝ → ℝ}

/-- A map given by a map of the plane and one of the heights, as a map of the thickening. -/
def pictureMap (U : TopologicalSpace.Opens ℂ) (φ : ℂ → ℂ) (h : ℝ → ℝ)
    (x : U × openUnitInterval) : EuclideanSpace ℝ (Fin 3) :=
  pictureEquiv (φ x.1, h x.2)

/-- Smooth parts give a smooth map. -/
theorem contMDiff_pictureMap (hφ : ∀ z ∈ U, ContDiffAt ℝ ∞ φ z)
    (hh : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ h t) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ (pictureMap U φ h) := fun x =>
  pictureEquiv.contDiff.contMDiff.contMDiffAt.comp x
    (((hφ _ x.1.2).contMDiffAt.comp x (contMDiff_subtype_val.comp contMDiff_fst).contMDiffAt
      ).prodMk_space
    ((hh _ x.2.2).contMDiffAt.comp x (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt))

/-- Injective parts give an injective map. -/
theorem injective_pictureMap (hφ : InjOn φ U) (hh : InjOn h (Ioo 0 1)) :
    Function.Injective (pictureMap U φ h) := fun x y e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (pictureEquiv.injective e)
  exact Prod.ext (Subtype.ext (hφ x.1.2 y.1.2 e1)) (Subtype.ext (hh x.2.2 y.2.2 e2))

/-- A horizontal and a vertical part preserving orientation give a map of the plane times the
line that does. -/
theorem preservesOrientationAt_pictureEquiv_prodMap {v : ℂ × ℝ} (hφ : DifferentiableAt ℝ φ v.1)
    (hh : DifferentiableAt ℝ h v.2) (hφd : 0 < LinearMap.det (fderiv ℝ φ v.1).toLinearMap)
    (hhd : 0 < deriv h v.2) :
    PreservesOrientationAt (Manifold.planeOrientation.prod ManifoldOrientation.real)
        (standardOrientation 3) (fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2)) v ∧
      MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3)
        (fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2)) v := by
  have hD : HasFDerivAt (fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2))
      ((pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((fderiv ℝ φ v.1).prodMap (fderiv ℝ h v.2))) v :=
    (pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp v
      ((hφ.hasFDerivAt.comp v hasFDerivAt_fst).prodMk (hh.hasFDerivAt.comp v hasFDerivAt_snd))
  refine ⟨?_, ?_⟩
  · have e : differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3)
        (fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2)) v =
        (pictureEquiv : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
          ((fderiv ℝ φ v.1).prodMap (fderiv ℝ h v.2)) := by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hD.fderiv
    have hA : PreservesOrientation ((fderiv ℝ φ v.1).toLinearMap.prodMap
        (fderiv ℝ h v.2).toLinearMap)
        (prodOrientation (Manifold.planeOrientation.orient v.1) realOrientation)
        (prodOrientation (Manifold.planeOrientation.orient v.1) realOrientation) := by
      refine PreservesOrientation.prodMap ((preservesOrientation_self_iff_det_pos _ _).2 hφd)
        ((preservesOrientation_self_iff_det_pos _ _).2 ?_)
      rw [← LinearMap.det_toMatrix (Basis.singleton (Fin 1) ℝ), Matrix.det_fin_one,
        LinearMap.toMatrix_apply]
      simpa using hhd
    show PreservesOrientation (differential (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3)
      (fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2)) v).toLinearMap _ _
    rw [e]
    exact hA.comp preservesOrientation_pictureEquiv
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt.mdifferentiableAt

/-- Orientation preserving parts give an orientation preserving map. -/
theorem isOrientationPreserving_pictureMap (hφ : ∀ z ∈ U, DifferentiableAt ℝ φ z)
    (hh : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ h t)
    (hφd : ∀ z ∈ U, 0 < LinearMap.det (fderiv ℝ φ z).toLinearMap)
    (hhd : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv h t) :
    IsOrientationPreserving (Skein.thickeningOrientation (Manifold.planeOrientation.restrict U))
      (standardOrientation 3) (pictureMap U φ h) := fun x => by
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : U → ℂ) := contMDiff_subtype_val
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : openUnitInterval → ℝ) := contMDiff_subtype_val
  have hval := (Manifold.planeOrientation.isOrientationPreserving_restrict U).prodMap
    (ManifoldOrientation.real.isOrientationPreserving_restrict openUnitInterval)
    (hu.mdifferentiable (by simp)) (ht.mdifferentiable (by simp))
  obtain ⟨h1, h2⟩ := preservesOrientationAt_pictureEquiv_prodMap (h := h)
    (v := ((x.1 : ℂ), (x.2 : ℝ))) (hφ _ x.1.2) (hh _ x.2.2) (hφd _ x.1.2) (hhd _ x.2.2)
  exact PreservesOrientationAt.comp (f := Prod.map Subtype.val Subtype.val)
    (g := fun w : ℂ × ℝ => pictureEquiv (φ w.1, h w.2)) h1 (hval x) h2
    ((hu.prodMap ht).mdifferentiableAt (by simp))

end Canon.FourPuncturedSphere

end
