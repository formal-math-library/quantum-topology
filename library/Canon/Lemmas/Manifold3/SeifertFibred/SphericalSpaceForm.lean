/-
Spherical space forms of dimension three are Seifert fibred.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.SphereQuotient
import Canon.Riemannian.SphericalSpaceForm

/-!
# Spherical space forms

A finite group acting freely by isometries on the 3-sphere keeps a fibration of it by great
circles, whose images make the quotient Seifert fibred.

## Main results

* `Manifold3.nonempty_seifertFibration_of_isSphericalSpaceForm`
-/

open Set Function Metric Topology
open scoped Manifold Quaternion ContDiff

noncomputable section

namespace Manifold3

/-- **An orientable spherical space form of dimension three is Seifert fibred.** -/
theorem nonempty_seifertFibration_of_isSphericalSpaceForm {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : IsOrientableManifold M)
    (h : Riemannian.IsSphericalSpaceForm 3 M) : Nonempty (SeifertFibration M) := by
  have := hM.1
  obtain ⟨Γ, hfin, hfree, π, hsurj, hloc, hfib⟩ := h
  let L : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple
  let conj : (e : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) →
      (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) →* (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    fun e =>
      { toFun := fun γ => (e.trans γ).trans e.symm
        map_one' := by ext x <;> simp
        map_mul' := fun γ γ' => by ext x <;> simp }
  have hfinite : ∀ e, Finite (Γ.map (conj e)) := fun e =>
    Finite.of_surjective _ ((conj e).subgroupMap_surjective Γ)
  -- freeness on all vectors that are not zero
  have hfree' : ∀ e, ∀ δ ∈ Γ.map (conj e), ∀ x : ℍ[ℝ], x ≠ 0 → δ x = x → δ = 1 := by
    rintro e _ ⟨γ, hγ, rfl⟩ x hx hfix
    have hn : ‖e x‖ ≠ 0 := by rwa [e.norm_map, norm_ne_zero_iff]
    have h1 : γ (e x) = e x := by
      have := congrArg e hfix
      simpa [conj] using this
    have hg := hfree γ hγ ⟨‖e x‖⁻¹ • e x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
      (show γ (‖e x‖⁻¹ • e x) = ‖e x‖⁻¹ • e x by rw [map_smul, h1])
    rw [hg, map_one]
  have := hfinite L
  obtain ⟨e, he⟩ := Quaternion.exists_coordinates_keep_circles (Γ.map (conj L)) (hfree' L)
  let E : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := e.symm.trans L
  have hcirc : ∀ δ ∈ Γ.map (conj E), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x, δ ((Complex.I : ℍ[ℝ]) * x) = s • ((Complex.I : ℍ[ℝ]) * δ x) := by
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨s, hs, hx⟩ := he (conj L γ) ⟨γ, hγ, rfl⟩
    exact ⟨s, hs, fun x => by simpa [conj, E] using hx x⟩
  let Φ : sphere (0 : ℍ[ℝ]) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    E.toHomeomorph.subtype fun x => by
      simp [E.norm_map]
  have := hfinite E
  refine SphereCircles.nonempty_seifertFibration_of_sphere_quotient hM (Γ.map (conj E))
    (hfree' E) hcirc (π := π ∘ Φ) (hloc.contMDiff.continuous.comp Φ.continuous)
    (hloc.isLocalHomeomorph.isOpenMap.comp Φ.isOpenMap) (hsurj.comp Φ.surjective) fun x y => ?_
  rw [comp_apply, comp_apply, hfib]
  constructor
  · rintro ⟨γ, hγ, he'⟩
    refine ⟨conj E γ, ⟨γ, hγ, rfl⟩, E.injective ?_⟩
    show E (E.symm (γ (E x))) = E y
    rw [E.apply_symm_apply]
    exact he'
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, he'⟩
    refine ⟨γ, hγ, ?_⟩
    show γ (E x) = E y
    rw [← he']
    exact (E.apply_symm_apply _).symm

end Manifold3

end
