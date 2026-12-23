import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# Tangent vectors of a submanifold are the velocities of its curves

## Main results

* `EmbeddedKahler.mem_tangent_iff_exists_smooth_curve`: the vectors of `EmbeddedKahler.tangent Y y`
  are the velocities at `y` of the smooth curves in the submanifold `Y`.
-/

open Filter Set

open scoped ContDiff Topology

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The tangent space of a submanifold consists of the velocities of its curves.** For a
submanifold `Y` of dimension `d` of a finite-dimensional space, the vectors of `tangent Y y` are the
derivatives at `0` of the smooth curves `γ` in `Y` with `γ 0 = y`. -/
theorem mem_tangent_iff_exists_smooth_curve [FiniteDimensional ℂ E] {d : ℕ} {Y : Set E}
    (hY : HigherBord.IsSubmanifold d Y) {y : E} (hy : y ∈ Y) {v : E} :
    v ∈ tangent Y y ↔ ∃ γ : ℝ → E, γ 0 = y ∧ HasDerivAt γ v 0 ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ Y ∧ ContDiffAt ℝ ∞ γ t := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  obtain ⟨A, s, O, T, hO, hT, hyO, hs, hA, hsT⟩ := HigherBord.exists_flatChart hY hy
  have hAy : A y ∈ T := (hA y ⟨hy, hyO⟩).1
  have hsy : s (A y) = y := (hA y ⟨hy, hyO⟩).2
  have hds : HasFDerivAt s (fderiv ℝ s (A y)) (A y) :=
    ((hs.contDiffAt (hT.mem_nhds hAy)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · intro hv
    have hc : HasDerivAt (fun t : ℝ => A y + t • A v) (A v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A v)).const_add (A y)
    have hc₀ : A y + (0 : ℝ) • A v = A y := by simp
    have hcT : ∀ᶠ t in 𝓝 (0 : ℝ), A y + t • A v ∈ T :=
      hc.continuousAt.eventually_mem (by rw [hc₀]; exact hT.mem_nhds hAy)
    have hAv : fderiv ℝ s (A y) (A v) = v := by
      have h₁ : tangent Y y ≤ LinearMap.ker
          (((fderiv ℝ s (A y)).comp A - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
        refine Submodule.span_le.2 fun w hw => sub_eq_zero.2 ?_
        have h₂ : HasFDerivWithinAt (s ∘ A) (ContinuousLinearMap.id ℝ E) Y y :=
          (hasFDerivWithinAt_id y Y).congr_of_eventuallyEq (by
            filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO)] with
              z hz hz' using (hA z ⟨hz, hz'⟩).2) hsy
        exact ((hds.comp y A.hasFDerivAt).hasFDerivWithinAt.unique_on h₂) hw
      exact sub_eq_zero.1 (h₁ hv)
    refine ⟨fun t => s (A y + t • A v), by simp [hsy], ?_, ?_⟩
    · have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hc₀]; exact hds) hc
      rwa [hAv] at h
    · filter_upwards [hcT] with t ht
      exact ⟨(hsT _ ht).1.1, (hs.contDiffAt (hT.mem_nhds ht)).comp t
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))⟩
  · rintro ⟨γ, rfl, hγ, h⟩
    refine Submodule.subset_span ?_
    have h₁ := hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := γ ⁻¹' Y)
      (tangentConeAt_of_mem_nhds (𝕜 := ℝ) (h.mono fun _ h => h.1) ▸ mem_univ (1 : ℝ))
    simpa using tangentConeAt_mono (image_preimage_subset γ Y) h₁

end EmbeddedKahler
