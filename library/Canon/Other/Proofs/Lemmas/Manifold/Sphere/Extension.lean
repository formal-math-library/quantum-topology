import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereMappingClass

/-!
# Diffeomorphisms of the round sphere extend over space

An orientation preserving diffeomorphism of the round sphere is isotopic to the identity, so it
extends radially to a diffeomorphism of space; a reflection takes care of the others.

## Main results

* `Canon.exists_diffeomorph_extend_sphere`
-/

noncomputable section

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

namespace Canon

open Manifold.RadialCollar (direction contMDiffOn_direction coe_direction)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The map of space that follows a family of maps of the sphere on the round spheres, from its
member `0` near the origin to its member `1` on and outside the sphere of radius one half. -/
private def radialTrack (F : ℝ × UnitSphere 2 → UnitSphere 2) (x : E3) : E3 :=
  ‖x‖ • (F (Real.smoothTransition (4 * ‖x‖ - 1), direction x) : E3)

private theorem norm_radialTrack (F : ℝ × UnitSphere 2 → UnitSphere 2) (x : E3) :
    ‖radialTrack F x‖ = ‖x‖ := by
  rw [radialTrack, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

private theorem norm_smul_direction (x : E3) : ‖x‖ • (direction x : E3) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coe_direction hx, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

private theorem contDiff_radialTrack {F : ℝ × UnitSphere 2 → UnitSphere 2}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F) (h0 : ∀ u, F (0, u) = u) :
    ContDiff ℝ ∞ (radialTrack F) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E3) (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [mem_ball_zero_iff] at hy
    rw [radialTrack, Real.smoothTransition.zero_of_nonpos (by linarith), h0, norm_smul_direction]
    rfl
  · have hn : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x := contDiffAt_norm ℝ hx
    have hs : ContDiffAt ℝ ∞ (fun y : E3 => Real.smoothTransition (4 * ‖y‖ - 1)) x :=
      Real.smoothTransition.contDiffAt.comp x ((contDiffAt_const.mul hn).sub contDiffAt_const)
    have hd : ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction x :=
      contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun y : E3 => (F (Real.smoothTransition (4 * ‖y‖ - 1), direction y) : E3)) x :=
      contMDiff_coe_sphere.contMDiffAt.comp x
        (hF.contMDiffAt.comp x (hs.contMDiffAt.prodMk hd))
    exact hn.smul (contMDiffAt_iff_contDiffAt.1 h)

private theorem radialTrack_radialTrack {F G : ℝ × UnitSphere 2 → UnitSphere 2}
    (h : ∀ t u, G (t, F (t, u)) = u) (x : E3) : radialTrack G (radialTrack F x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialTrack]
  set t := Real.smoothTransition (4 * ‖x‖ - 1)
  have hF : radialTrack F x = ‖x‖ • (F (t, direction x) : E3) := rfl
  have hne : radialTrack F x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_radialTrack, norm_ne_zero_iff]
    exact hx
  have hdir : direction (radialTrack F x) = F (t, direction x) := Subtype.ext (by
    rw [coe_direction hne, norm_radialTrack, hF, inv_smul_smul₀ (norm_ne_zero_iff.2 hx)])
  show ‖radialTrack F x‖ • (G (_, direction (radialTrack F x)) : E3) = x
  rw [norm_radialTrack, hdir, h, norm_smul_direction]

/-- An isotopy of the sphere from the identity gives an extension of its end over space. -/
private theorem exists_extend_of_isotopic {f : UnitSphere 2 → UnitSphere 2}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set (UnitSphere 2)) f) :
    ∃ H : E3 ≃ₘ[ℝ] E3, ∀ u : UnitSphere 2, H u = f u := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := hf
  have hG0 : ∀ u, G (0, u) = u := fun u => by
    conv_lhs => rw [← h0 u, hGF]
  refine ⟨⟨⟨radialTrack F, radialTrack G, radialTrack_radialTrack hGF,
    radialTrack_radialTrack hFG⟩, (contDiff_radialTrack hF h0).contMDiff,
    (contDiff_radialTrack hG hG0).contMDiff⟩, fun u => ?_⟩
  show radialTrack F u = _
  have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
  have hd : direction (u : E3) = u := Subtype.ext (by
    rw [coe_direction (ne_zero_of_mem_unit_sphere u), hu, inv_one, one_smul])
  rw [radialTrack, hu, Real.smoothTransition.one_of_one_le (by norm_num), hd, h1, one_smul]

/-- A diffeomorphism of the round sphere extends to a diffeomorphism of space. -/
theorem exists_diffeomorph_extend_sphere (φ : UnitSphere 2 ≃ₜ UnitSphere 2)
    (hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ) (hφ' : ContMDiff (𝓡 2) (𝓡 2) ∞ φ.symm) :
    ∃ H : E3 ≃ₘ[ℝ] E3, ∀ u : UnitSphere 2, H u = φ u := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set o := ManifoldOrientation.sphere 2
  have key : ∀ (ψ : UnitSphere 2 ≃ₜ UnitSphere 2) (h : ψ ∈ diffeomorphismGroup (𝓡 2) _),
      IsOrientationPreserving o o ψ → ∃ H : E3 ≃ₘ[ℝ] E3, ∀ u : UnitSphere 2, H u = ψ u :=
    fun ψ h ho => by
      have := MappingClassGroup.subsingleton_sphere o
      exact exists_extend_of_isotopic (MappingClassGroup.mk_eq_one_iff.1
        (Subsingleton.elim (MappingClassGroup.mk o ∅ ⟨ψ, h, ho, image_empty _⟩) 1))
  have hd : ∀ u, Bijective (differential (𝓡 2) (𝓡 2) φ u) := fun u =>
    ((({ φ.toEquiv with contMDiff_toFun := hφ, contMDiff_invFun := hφ' } :
      UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2).mfderivToContinuousLinearEquiv (by simp) u).bijective)
  have : PreconnectedSpace (UnitSphere 2) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨u₀⟩ : Nonempty (UnitSphere 2) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  by_cases ho : IsOrientationPreserving o o φ
  · exact key φ ⟨hφ, hφ'⟩ ho
  have hr : IsOrientationPreserving o (-o) φ := fun u => by
    rcases preservesOrientationAt_or_neg (o := o) (o' := o) (hd u₀) with h | h
    · exact (ho fun y => h.of_isPreconnected (s := univ) isPreconnected_univ
        (fun z _ => (hφ.of_le (by simp)) z) (fun z _ => hd z) (mem_univ _) (mem_univ y)).elim
    · exact h.of_isPreconnected (s := univ) isPreconnected_univ
        (fun z _ => (hφ.of_le (by simp)) z) (fun z _ => hd z) (mem_univ _) (mem_univ u)
  let e := (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ.reflection
  have he : LinearMap.det e.toLinearEquiv.toLinearMap < 0 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  set r := sphereIsometryMap e
  have hrs : r ∈ diffeomorphismGroup (𝓡 2) (UnitSphere 2) :=
    ⟨contMDiff_sphereIsometryMap e, contMDiff_sphereIsometryMap e.symm⟩
  have hro : IsOrientationPreserving (-o) o r := by
    have h := isOrientationPreserving_neg_neg_iff.2 (isOrientationReversing_sphereIsometryMap e he)
    rwa [neg_neg] at h
  obtain ⟨H, hH⟩ := key (r * φ) (mul_mem hrs ⟨hφ, hφ'⟩)
    (hro.comp hr (hrs.1.mdifferentiable (by simp)) (hφ.mdifferentiable (by simp)))
  refine ⟨H.trans e.symm.toContinuousLinearEquiv.toDiffeomorph, fun u => ?_⟩
  show e.symm (H u) = _
  rw [hH]
  exact e.symm_apply_apply _

end Canon

end
