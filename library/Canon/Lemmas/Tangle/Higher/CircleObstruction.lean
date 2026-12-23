import Canon.Lemmas.Tangle.Higher.Framing
import Canon.Lemmas.Tangle.Higher.GaussExamples
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Circles in a Euclidean plane are not framed

In a Euclidean plane with its framing by itself the unit circle, read through any linear isometry
with `ℂ`, has no framing of codimension one: after the transport to `ℂ` its Gauss map is the map of
degree two of `HigherTangle.not_exists_homotopy_lineProj_sq`.

## Main statements

* `HigherTangle.isEmpty_framing_preimage_circle`: the obstruction.
-/

open scoped ContDiff

namespace HigherTangle

open HigherBord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The preimage of the unit circle under a linear isometry `e` of a plane with `ℂ` has no framing
of codimension one for the framing of the plane by itself, whatever the base line. -/
theorem isEmpty_framing_preimage_circle (e : V ≃ₗᵢ[ℝ] ℂ) (P₀ : Submodule ℝ V) :
    IsEmpty (Framing (StableFraming.self V) 1 (e ⁻¹' Metric.sphere (0 : ℂ) 1) P₀) := by
  refine ⟨fun F => not_exists_homotopy_lineProj_sq ?_⟩
  let x : Metric.sphere (0 : ℂ) 1 → ↥(e ⁻¹' Metric.sphere (0 : ℂ) 1) := fun z =>
    ⟨e.symm z, by simp⟩
  let conj : (V →L[ℝ] V) → ℂ →L[ℝ] ℂ := fun A =>
    (e.toContinuousLinearEquiv : V →L[ℝ] ℂ).comp
      (A.comp (e.symm.toContinuousLinearEquiv : ℂ →L[ℝ] V))
  have hconj : ∀ K : Submodule ℝ V,
      conj K.starProjection = (K.map (e.toLinearEquiv : V →ₗ[ℝ] ℂ)).starProjection := fun K => by
    ext1 v
    exact (Submodule.starProjection_map_apply e K v).symm
  have heq : ∀ (y : ↥(e ⁻¹' Metric.sphere (0 : ℂ) 1)) t,
      conj (F.toFun y t).1 =
        ((F.toFun y t).toSubmodule.map (e.toLinearEquiv : V →ₗ[ℝ] ℂ)).starProjection := fun y t =>
    (congrArg conj ((ContinuousLinearMap.IsStarProjection.ext_iff (F.toFun y t).2.1
      isStarProjection_starProjection).mpr (Submodule.range_starProjection _).symm)).trans
      (hconj _)
  refine ⟨fun p => conj (F.toFun (x p.1) p.2).1,
    (P₀.map (e.toLinearEquiv : V →ₗ[ℝ] ℂ)).starProjection, ?_, fun p => ?_, fun z => ?_, fun z => ?_⟩
  · have hx : Continuous x := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact continuous_const.clm_comp
      ((continuous_subtype_val.comp (F.continuous_toFun.comp
        ((hx.comp continuous_fst).prodMk continuous_snd))).clm_comp continuous_const)
  · simp only [heq]
    exact isStarProjection_starProjection
  · have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    simp only [heq]
    refine (ContinuousLinearMap.IsStarProjection.ext_iff isStarProjection_starProjection
      (StarProjection.isStarProjection_lineProj (by simp [hz]))).mpr ?_
    rw [Submodule.range_starProjection, F.map_zero_eq (x z), ← orthogonal_tangentSpace_circle hz]
    have ht := tangentSpace_preimage_linear (x' := e.symm z)
      (e.toContinuousLinearEquiv : V →L[ℝ] ℂ) (N := Metric.sphere (0 : ℂ) 1) (by simp)
      (F := circleEq) (by simpa using isLocalEquation_circle hz) fun y => by
        obtain ⟨v, hv⟩ := (isLocalEquation_circle hz).2.1 y
        exact ⟨e.symm v, by simpa using hv⟩
    change ((tangentSpace (e ⁻¹' Metric.sphere (0 : ℂ) 1) (e.symm z))ᗮ).map _ = _
    rw [show tangentSpace (e ⁻¹' Metric.sphere (0 : ℂ) 1) (e.symm z) = _ from ht]
    ext v
    simp only [Submodule.mem_map, Submodule.mem_orthogonal, Submodule.mem_comap]
    constructor
    · rintro ⟨w, hw, rfl⟩ u hu
      have h := hw (e.symm u) (by simpa using hu)
      rw [← e.inner_map_map, e.apply_symm_apply] at h
      exact h
    · intro hv
      refine ⟨e.symm v, fun u hu => ?_, by simp⟩
      have h := hv (e u) (by simpa using hu)
      rw [← e.apply_symm_apply v, e.inner_map_map] at h
      exact h
  · simp only [heq, F.map_one]

end HigherTangle
