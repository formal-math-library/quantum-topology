import Canon.Other.Proofs.Lemmas.Knot.Alexander.GenericSlicing
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereCircles
import Canon.Other.Proofs.Lemmas.Knot.Alexander.SphereImage
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Terminal
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.PrimeSummand.Coordinates

/-!
# The smooth Schoenflies theorem in space

A compact connected surface in space separated by each of its circles is carried to the round
sphere by a diffeomorphism of space. So a smoothly embedded sphere in space is the image of the
round sphere under an ambient isotopy.

## Main results

* `Canon.Alexander.isRoundable_of_separatedByCircles`
* `Canon.Alexander.exists_isotopy_image_sphere`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.Alexander

/-- **Alexander's theorem**: a compact connected surface in space on which every embedded circle
separates is carried to the round sphere by a diffeomorphism of space. -/
theorem isRoundable_of_separatedByCircles {S : Set (ℂ × ℝ)} (u : DefiningFunction S)
    (hS : IsCompact S) (hc : IsConnected S) (hsep : SeparatedByCircles S) : IsRoundable S := by
  obtain ⟨Φ, hfin, hone⟩ := exists_linearEquiv_generic u hS
  obtain ⟨L, ⟨D⟩⟩ := exists_slicing (u.map Φ.toDiffeomorph) (hS.image Φ.toDiffeomorph.continuous)
    (hc.image _ Φ.toDiffeomorph.continuous.continuousOn) (hsep.image Φ.toDiffeomorph) hfin hone
  refine IsRoundable.of_image Φ.toDiffeomorph (IsRoundable.of_image L ?_)
  rw [← D.capped_self]
  exact Slicing.isRoundable_capped (fun _ hT h => hT.isRoundable_capped_terminal h) D.piece_self

/-- An embedded sphere in `ℂ × ℝ` is roundable. -/
theorem isRoundable_image_roundSphere {f : ℂ × ℝ → ℂ × ℝ}
    (hf : ∀ x ∈ roundSphere, ContDiffAt ℝ ∞ f x) (hinj : InjOn f roundSphere)
    (himm : ∀ x ∈ roundSphere, ∀ v, fderiv ℝ sqNorm x v = 0 → fderiv ℝ f x v = 0 → v = 0) :
    IsRoundable (f '' roundSphere) := by
  obtain ⟨u⟩ := exists_definingFunction_image hf hinj himm
  have hc : ContinuousOn f roundSphere := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  exact isRoundable_of_separatedByCircles u (isCompact_roundSphere.image_of_continuousOn hc)
    (isConnected_roundSphere.image f hc) (separatedByCircles_image hc hinj)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.Knot (cylCoord image_cylCoord_sphere sqNorm_cylCoord)

/-- **The smooth Schoenflies theorem in space**: an embedded sphere is the image of the unit
sphere under an ambient isotopy. -/
theorem exists_isotopy_image_sphere {f : E3 → E3} (hf : ∀ x ∈ sphere 0 1, ContDiffAt ℝ ∞ f x)
    (hinj : InjOn f (sphere 0 1))
    (himm : ∀ x ∈ sphere 0 1, ∀ v, ⟪x, v⟫ = 0 → fderiv ℝ f x v = 0 → v = 0) :
    ∃ Ψ : AmbientIsotopy, Ψ.toFun 1 '' sphere 0 1 = f '' sphere 0 1 := by
  set L : E3 ≃L[ℝ] ℂ × ℝ := cylCoord
  set f' : ℂ × ℝ → ℂ × ℝ := L ∘ f ∘ L.symm
  have hmem : ∀ y ∈ roundSphere, L.symm y ∈ sphere (0 : E3) 1 := fun y hy => by
    rw [← image_cylCoord_sphere] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [L.symm_apply_apply]
  obtain ⟨Φ, hΦ⟩ := isRoundable_image_roundSphere (f := f')
    (fun y hy => L.contDiff.contDiffAt.comp y ((hf _ (hmem y hy)).comp y L.symm.contDiff.contDiffAt))
    (fun a ha b hb h => L.symm.injective (hinj (hmem a ha) (hmem b hb) (L.injective h)))
    fun y hy v hv hv' => by
      have hd : HasFDerivAt f' ((L : E3 →L[ℝ] ℂ × ℝ).comp ((fderiv ℝ f (L.symm y)).comp
          (L.symm : ℂ × ℝ →L[ℝ] E3))) y :=
        L.hasFDerivAt.comp y
          (((hf _ (hmem y hy)).differentiableAt (by simp)).hasFDerivAt.comp y L.symm.hasFDerivAt)
      rw [hd.fderiv] at hv'
      have hn : HasFDerivAt sqNorm ((2 • innerSL ℝ (L.symm y)).comp
          (L.symm : ℂ × ℝ →L[ℝ] E3)) y := by
        refine ((hasStrictFDerivAt_norm_sq (L.symm y)).hasFDerivAt.comp y
          L.symm.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        show sqNorm p = ‖L.symm p‖ ^ 2
        rw [← sqNorm_cylCoord]
        exact congrArg sqNorm (L.apply_symm_apply p).symm
      rw [hn.fderiv] at hv
      refine (map_eq_zero_iff L.symm L.symm.injective).1 (himm _ (hmem y hy) _ ?_
        ((map_eq_zero_iff L L.injective).1 hv'))
      simpa using hv
  set F : E3 → E3 := fun x => L.symm (Φ (L x))
  set F' : E3 → E3 := fun x => L.symm (Φ.symm (L x))
  have hF : ContDiff ℝ ∞ F := L.symm.contDiff.comp (Φ.contDiff.comp L.contDiff)
  have hF' : ContDiff ℝ ∞ F' := L.symm.contDiff.comp (Φ.symm.contDiff.comp L.contDiff)
  have h1 : LeftInverse F' F := fun x => by simp [F, F']
  have h2 : Function.RightInverse F' F := fun x => by simp [F, F']
  have himg : F '' sphere 0 1 = f '' sphere 0 1 := by
    have : Φ '' (L '' sphere 0 1) = L '' (f '' sphere 0 1) := by
      rw [image_cylCoord_sphere, hΦ, ← image_cylCoord_sphere, ← image_comp, ← image_comp]
      exact image_congr fun x _ => by simp [f', L]
    calc F '' sphere 0 1 = L.symm '' (Φ '' (L '' sphere 0 1)) := by
          rw [← image_comp, ← image_comp]; rfl
      _ = f '' sphere 0 1 := by rw [this, ← image_comp]; simp
  have hd0 : HasFDerivAt F (fderiv ℝ F 0) 0 := (hF.differentiable (by simp) 0).hasFDerivAt
  have hne : (fderiv ℝ F 0).det ≠ 0 := fun h0 => by
    have hc := ((hF'.differentiable (by simp) (F 0)).hasFDerivAt.comp 0 hd0).fderiv
    rw [show F' ∘ F = id from funext h1, fderiv_id] at hc
    have h3 : LinearMap.det ((((fderiv ℝ F' (F 0)).comp (fderiv ℝ F 0)) : E3 →L[ℝ] E3) :
        E3 →ₗ[ℝ] E3) = 1 := by rw [← hc]; exact LinearMap.det_id
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h3
    exact one_ne_zero (h3.symm.trans (mul_eq_zero_of_right _ h0))
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨Ψ, hΨ⟩ := AmbientIsotopy.exists_eq_of_det_pos (Φ := fun x => F (-x))
      (Ψ := fun x => -F' x) (hF.comp contDiff_neg) hF'.neg (fun x => by simp [h1 (-x)])
      (fun x => by simp [h2 x]) <| by
      have hd0' : HasFDerivAt F (fderiv ℝ F 0) (-(0 : E3)) := by rwa [neg_zero]
      have hd1 : HasFDerivAt (fun x => F (-x)) ((fderiv ℝ F 0).comp (-ContinuousLinearMap.id ℝ E3)) 0 :=
        hd0'.comp 0 (hasFDerivAt_id (𝕜 := ℝ) (0 : E3)).neg
      rw [hd1.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp,
        show ((-ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
          (-1 : ℝ) • LinearMap.id by ext; simp,
        LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
      have h4 : LinearMap.det ((fderiv ℝ F 0 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) < 0 := hlt
      linarith
    refine ⟨Ψ, ?_⟩
    rw [← himg, image_congr fun x _ => hΨ x, show (fun x => F (-x)) = F ∘ Neg.neg from rfl,
      image_comp, Set.image_neg_eq_neg, neg_sphere, neg_zero]
  · obtain ⟨Ψ, hΨ⟩ := AmbientIsotopy.exists_eq_of_det_pos hF hF' h1 h2 hgt
    exact ⟨Ψ, by rw [← himg, image_congr fun x _ => hΨ x]⟩

end Canon.Alexander

end
