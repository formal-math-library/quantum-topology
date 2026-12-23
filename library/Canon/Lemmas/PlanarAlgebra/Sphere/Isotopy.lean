/-
Isotopies of the sphere, seen in the plane.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.Orientation.ModelDet
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarAlgebra.Sphere.Plane
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Canon.Manifold.Orientation.Sphere

/-!
# Isotopies of the sphere, seen in the plane

The sphere is the plane with a point at infinity. An isotopy of the sphere which carries a disc of
the plane into the plane is an orientation-preserving diffeomorphism on this disc.

## Main results

* `PlanarAlgebra.exists_isOrientedDiffeo_eqOn`: an isotopy of the sphere on a disc of the plane.
-/

open Set Metric Filter Topology Manifold
open scoped ContDiff EuclideanSpace

noncomputable section

namespace PlanarAlgebra

variable {F : Published2.AmbientIsotopy (𝓡 2) TwoSphere} {t : ℝ}

/-- The stages of an isotopy of the sphere preserve its orientation. -/
theorem preserves_stage (o : Manifold.Orientation (𝓡 2) TwoSphere) : o.Preserves o (F.stage t) :=
  o.preserves_of_diffeomorph_family F.stage (contMDiff_snd.comp F.track.contMDiff)
    (Diffeomorph.ext fun x => congrArg Prod.snd (F.track_zero x)) t

/-- An isotopy of the sphere, seen in the plane, has positive Jacobian. -/
theorem det_fderiv_pos {ψ : ℂ → ℂ} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (h : F.stage t ∘ toSphere =ᶠ[𝓝 z] toSphere ∘ ψ) : 0 < (fderiv ℝ ψ z).det := by
  have hd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) toSphere z := fun z =>
    (isLocalDiffeomorph_toSphere z).contMDiffAt.mdifferentiableAt (by simp)
  set w := (Module.finBasis ℝ ℂ).orientation
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 2) TwoSphere,
      ∀ z, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).PreservesAt o toSphere z := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      (sphereOrientation 2) ((isLocalDiffeomorph_toSphere 0).mfderivToContinuousLinearEquiv
        (by simp)).bijective with h | h
    · exact ⟨_, fun z => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
        (fun y _ => isLocalDiffeomorph_toSphere y) (mem_univ _) (mem_univ z)⟩
    · exact ⟨_, fun z => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) isPreconnected_univ
        (fun y _ => isLocalDiffeomorph_toSphere y) (mem_univ _) (mem_univ z)⟩
  refine Manifold.Orientation.det_pos_of_preservesAt_ofModel
    (Manifold.Orientation.PreservesAt.of_comp_left (ho (ψ z)) ?_ (hd _) hψ.mdifferentiableAt)
  exact (Manifold.Orientation.PreservesAt.comp (preserves_stage o (toSphere z)) (ho z)
    ((F.stage t).contMDiff.mdifferentiable (by simp) _) (hd z)).congr_of_eventuallyEq h

/-- **An isotopy of the sphere that keeps a disc of the plane in the plane** is, on this disc, an
orientation-preserving diffeomorphism of the plane. -/
theorem exists_isOrientedDiffeo_eqOn {A : ℂ ≃ₜ ℂ} (hA : IsOrientedDiffeo A)
    (h : ∀ z ∈ A '' closedBall 0 1, F.stage t (toSphere z) ≠ infinity) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧
      ∀ z ∈ A '' closedBall 0 1, toSphere (φ z) = F.stage t (toSphere z) := by
  set W : Set ℂ := {z | F.stage t (toSphere (A z)) ≠ infinity}
  set ψ : ℂ → ℂ := fun z => ofSphere (F.stage t (toSphere (A z)))
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun z => F.stage t (toSphere (A z)) :=
    (F.stage t).contMDiff.comp (contMDiff_toSphere.comp hA.1.contMDiff)
  have hW : IsOpen W := isOpen_compl_singleton.preimage hs.continuous
  have hψ : ∀ z ∈ W, toSphere (ψ z) = F.stage t (toSphere (A z)) := fun z hz => toSphere_ofSphere hz
  have hψs : ContDiffOn ℝ ∞ ψ W :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_ofSphere.comp hs.contMDiffOn fun z hz => hz)
  have hdet : ∀ z ∈ W, 0 < (fderiv ℝ ψ z).det := fun z hz => by
    have h1 : DifferentiableAt ℝ (ψ ∘ A.symm) (A z) := by
      refine DifferentiableAt.comp _ ?_ (hA.2.1.differentiable (by simp) _)
      rw [A.symm_apply_apply]
      exact (hψs.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have h2 : F.stage t ∘ toSphere =ᶠ[𝓝 (A z)] toSphere ∘ ψ ∘ A.symm := by
      filter_upwards [(A.isOpenMap W hW).mem_nhds (mem_image_of_mem A hz)]
      rintro _ ⟨w, hw, rfl⟩
      simp [hψ w hw]
    have h3 := fderiv_comp z h1 (hA.1.differentiable (by simp) z)
    rw [Function.comp_assoc, A.symm_comp_self, Function.comp_id] at h3
    rw [h3, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_pos h1 h2) (hA.2.2 z)
  have hsub : closedBall 0 1 ⊆ W := fun z hz => h _ (mem_image_of_mem A hz)
  obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hsub hψs
    (fun z hz w hw hzw => A.injective (toSphere_injective ((F.stage t).injective
      ((hψ z hz).symm.trans ((congrArg toSphere hzw).trans (hψ w hw))))))
    (fun z hz => (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      (hdet z hz).ne').bijective) (hdet 0 (hsub (mem_closedBall_self zero_le_one)))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨A.symm.trans ⟨⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩,
    (hΘ.contDiff 1).continuous, (hΘ'.contDiff 1).continuous⟩, ?_, ?_⟩
  · rw [FurtherNotions.PlanarIsotopy.isOrientedDiffeo_iff] at hA ⊢
    exact hA.symm.trans ⟨hΘ.contDiff 1, hΘ'.contDiff 1, hΘ.det_fderiv_pos 1⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← hψ z (hsub hz), ← hag.self_of_nhdsSet z hz]
    exact congrArg (fun z => toSphere (Θ 1 z)) (A.symm_apply_apply z)

end PlanarAlgebra
