/-
The exchange of two punctures of the sphere with three punctures.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap
import Canon.Surface.MappingClassGroup

/-!
# The exchange of two punctures of a sphere

The plane without the points `0` and `1` is the sphere with the punctures `0`, `1` and `∞`.  The map
`z ↦ 1 - z` is a diffeomorphism of it that preserves the orientation, exchanges the punctures `0`
and `1` and fixes `∞`.

## Main definitions

* `Surface.TwicePuncturedPlane.orientation`: the orientation of the plane.
* `Surface.TwicePuncturedPlane.exchange`: the diffeomorphism.
-/

noncomputable section

open Filter Topology Teichmuller Teichmuller.DecoratedSpace
open scoped Manifold ContDiff

namespace Surface.TwicePuncturedPlane

/-- The map `z ↦ 1 - z` of the plane without the points `0` and `1`. -/
def exchange : opens ≃ₜ opens where
  toFun z := ⟨1 - z, fun h => z.2 (by
    rcases h with h | h
    · exact Or.inr (sub_eq_zero.1 h).symm
    · exact Or.inl (by simpa using h))⟩
  invFun z := ⟨1 - z, fun h => z.2 (by
    rcases h with h | h
    · exact Or.inr (sub_eq_zero.1 h).symm
    · exact Or.inl (by simpa using h))⟩
  left_inv z := Subtype.ext (sub_sub_cancel _ _)
  right_inv z := Subtype.ext (sub_sub_cancel _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The plane without the points `0` and `1` is oriented as a part of the plane. -/
def orientation : Manifold.Orientation 𝓘(ℝ, ℂ) opens :=
  (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation).restrictOpens opens

/-- The map `z ↦ 1 - z` is an orientation-preserving diffeomorphism. -/
theorem exchange_mem : exchange ∈ Surface.diffeoGroup orientation (∅ : Set opens) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ exchange := by
    rw [Manifold.contMDiff_opens_iff]
    exact (contMDiff_iff_contDiff.2 (contDiff_const.sub contDiff_id)).comp contMDiff_subtype_val
  refine ⟨⟨⟨hs, hs, ?_⟩, fun x hx => ?_⟩, Set.image_empty _⟩
  · refine Manifold.Orientation.preserves_restrictOpens_of_eq (φ := fun z : ℂ => 1 - z)
      (contMDiff_iff_contDiff.2 (contDiff_const.sub contDiff_id)) (fun x => ?_) fun _ => rfl
    refine ⟨LinearEquiv.neg ℝ, fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv]
      have h : HasFDerivAt (fun z : ℂ => 1 - z) (-ContinuousLinearMap.id ℝ ℂ) (x : ℂ) :=
        (hasFDerivAt_id _).const_sub 1
      rw [h.fderiv]
      rfl
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans
        ((_root_.Orientation.map_eq_iff_det_pos _ (LinearEquiv.neg ℝ : ℂ ≃ₗ[ℝ] ℂ) (by simp)).2 ?_)
      have h : ((LinearEquiv.neg ℝ : ℂ ≃ₗ[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • LinearMap.id := by
        ext; simp
      rw [h, LinearMap.det_smul]
      simp
  · exact absurd hx
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 (isInteriorPoint x))

/-- The puncture `0`. -/
def zero : Puncture toSphere := ⟨((0 : ℂ) : OnePoint ℂ), coe_zero_notMem_range_toSphere⟩

/-- The puncture `1`. -/
def one : Puncture toSphere := ⟨((1 : ℂ) : OnePoint ℂ), coe_one_notMem_range_toSphere⟩

/-- The map `z ↦ 1 - z` acts on the punctures as it does on the Riemann sphere. -/
theorem punctureMap_exchange {q q' : Puncture toSphere}
    (h : (Homeomorph.subLeft (1 : ℂ)).onePointCongr q.1 = q'.1) :
    punctureMap toSphere exchange q = q' := by
  refine punctureMap_eq isPuncturedSurface_toSphere ?_
  have h1 := ((Homeomorph.subLeft (1 : ℂ)).onePointCongr.continuous.tendsto q.1).comp
    (tendsto_comap (f := toSphere))
  rwa [h] at h1

end Surface.TwicePuncturedPlane

end
