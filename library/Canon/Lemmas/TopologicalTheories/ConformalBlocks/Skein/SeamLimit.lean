/-
Points of a glued surface which approach a point of the seam in a given direction.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams

/-!
# Approaching the seam in a direction

Points off the seam of a glued surface whose collapses leave one of the two glued points in a
given direction, read in a chart at the point, converge to the point of the seam of that
direction.  So maps into a glued surface which are given through the collapse off the seam are
continuous at the seam as soon as their values there are the points of the right rays.

## Main results

* `BordismB.MarkedSurface.Glueing.tendsto_seam_left`: directions at the first point.
* `BordismB.MarkedSurface.Glueing.tendsto_seam_right`: directions at the second point.
* `BordismB.MarkedSurface.Glueing.tendsto_seam_rays`: points of the seam of given directions.
-/

open Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.MarkedSurface

/-- Every ray is that of a direction in linear coordinates. -/
theorem exists_eq_map_planeRay {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] V) (u : RaySpace V) :
    ∃ θ, u = Ray.map A (planeRay θ) := by
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Ray.map A.symm u)
  exact ⟨θ, by rw [hθ]; exact ((Ray.map A).apply_symm_apply u).symm⟩

namespace Glueing

variable {S S' : MarkedSurface} {p q : S.points}
  {c : RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  (G : S.Glueing p q c S') {α : Type*} {l : Filter α} {y : α → S'.surface.carrier}

/-- **Points leaving the first point in the direction `v`** converge to the point of the seam of
the ray of `v`. -/
theorem tendsto_seam_left {ρ : α → ℝ} (hρ : ∀ᶠ a in l, 0 < ρ a)
    {v : TangentSpace (𝓡 2) (p : S.surface.carrier)} (hv : v ≠ 0)
    (hne : ∀ᶠ a in l, y a ∉ Set.range G.seam)
    (hc : Tendsto (fun a => G.collapse (y a)) l (𝓝 (p : S.surface.carrier)))
    (hd : Tendsto (fun a => (ρ a)⁻¹ • (extChartAt (𝓡 2) (p : S.surface.carrier)
      (G.collapse (y a)) - extChartAt (𝓡 2) (p : S.surface.carrier) (p : S.surface.carrier))) l
        (𝓝 (v : EuclideanSpace ℝ (Fin 2)))) :
    Tendsto y l (𝓝 (G.seam (rayOfNeZero ℝ v hv))) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_
  obtain ⟨k, hk, hkz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hzs : z ∈ Set.range G.seam := by
    by_contra hzn
    exact hzn ((G.mem_range_seam_iff z).2 (tendsto_nhds_unique
      ((G.contMDiffAt_collapse hzn).continuousAt.tendsto.comp hkz) (hc.mono_left hk)))
  obtain ⟨u, rfl⟩ := hzs
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, -, -, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨θ, rfl⟩ := exists_eq_map_planeRay A u
  rw [← hΨ0] at hkz
  obtain ⟨ϑ, hϑ, ⟨r, hr, he⟩ | he | ⟨r, hr, he⟩⟩ := G.polar_cases hε hΨ hΨ0 hPlaw hQlaw k hkz
  · refine congrArg G.seam ?_
    rw [planeRay, Ray.map_apply]
    refine (ray_eq_iff _ _).2 (sameRay_of_tendsto (tendsto_inv_smul_extChartAt_sub
      (hP.contMDiffAt.mdifferentiableAt (by simp)) hP0 hA hr hϑ he) (hd.mono_left hk) ?_)
    filter_upwards [hr.eventually self_mem_nhdsWithin, hρ.filter_mono hk] with a h1 h2
    exact ((SameRay.refl _).pos_smul_left (inv_pos.2 h1)).pos_smul_right (inv_pos.2 h2)
  · obtain ⟨a, ha, ha'⟩ := ((hne.filter_mono hk).and he).exists
    exact absurd ⟨_, ha'.symm⟩ ha
  · exact absurd (Subtype.ext (tendsto_nhds_unique (hc.mono_left hk)
      (tendsto_of_eventually_eq_polar hQ.continuous hQ0 hr hϑ.neg he))) G.isGlueingMap.1

/-- **Points leaving the second point in the direction `v`** converge to the point of the seam
of the ray which the glueing map sends to that of `v`. -/
theorem tendsto_seam_right {ρ : α → ℝ} (hρ : ∀ᶠ a in l, 0 < ρ a)
    {v : TangentSpace (𝓡 2) (q : S.surface.carrier)} (hv : v ≠ 0)
    {u : RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
    (hu : c u = rayOfNeZero ℝ v hv)
    (hne : ∀ᶠ a in l, y a ∉ Set.range G.seam)
    (hc : Tendsto (fun a => G.collapse (y a)) l (𝓝 (q : S.surface.carrier)))
    (hd : Tendsto (fun a => (ρ a)⁻¹ • (extChartAt (𝓡 2) (q : S.surface.carrier)
      (G.collapse (y a)) - extChartAt (𝓡 2) (q : S.surface.carrier) (q : S.surface.carrier))) l
        (𝓝 (v : EuclideanSpace ℝ (Fin 2)))) :
    Tendsto y l (𝓝 (G.seam u)) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_
  obtain ⟨k, hk, hkz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hzs : z ∈ Set.range G.seam := by
    by_contra hzn
    exact G.collapse_ne_right z (tendsto_nhds_unique
      ((G.contMDiffAt_collapse hzn).continuousAt.tendsto.comp hkz) (hc.mono_left hk))
  obtain ⟨u', rfl⟩ := hzs
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, -, hQ, hQ0, hB, hcAB, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨θ, rfl⟩ := exists_eq_map_planeRay A u'
  rw [← hΨ0] at hkz
  obtain ⟨ϑ, hϑ, ⟨r, hr, he⟩ | he | ⟨r, hr, he⟩⟩ := G.polar_cases hε hΨ hΨ0 hPlaw hQlaw k hkz
  · exact absurd (Subtype.ext (tendsto_nhds_unique
      (tendsto_of_eventually_eq_polar hP.continuous hP0 hr hϑ he) (hc.mono_left hk)))
      G.isGlueingMap.1
  · obtain ⟨a, ha, ha'⟩ := ((hne.filter_mono hk).and he).exists
    exact absurd ⟨_, ha'.symm⟩ ha
  · refine congrArg G.seam (G.injective_glueingMap ?_)
    rw [hcAB, hu, planeRay, Ray.map_apply]
    refine (ray_eq_iff _ _).2 (sameRay_of_tendsto (tendsto_inv_smul_extChartAt_sub
      (hQ.contMDiffAt.mdifferentiableAt (by simp)) hQ0 hB hr hϑ.neg he) (hd.mono_left hk) ?_)
    filter_upwards [hr.eventually self_mem_nhdsWithin, hρ.filter_mono hk] with a h1 h2
    exact ((SameRay.refl _).pos_smul_left (inv_pos.2 h1)).pos_smul_right (inv_pos.2 h2)

/-- **Points of the seam of converging directions** converge to the point of the limit. -/
theorem tendsto_seam_rays {v : α → TangentSpace (𝓡 2) (p : S.surface.carrier)}
    {v₀ : TangentSpace (𝓡 2) (p : S.surface.carrier)} (hv₀ : v₀ ≠ 0)
    (hv : Tendsto (fun a => (v a : EuclideanSpace ℝ (Fin 2))) l
      (𝓝 (v₀ : EuclideanSpace ℝ (Fin 2))))
    (hy : ∀ᶠ a in l, ∃ h : v a ≠ 0, y a = G.seam (rayOfNeZero ℝ (v a) h)) :
    Tendsto y l (𝓝 (G.seam (rayOfNeZero ℝ v₀ hv₀))) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz => ?_
  obtain ⟨k, hk, hkz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hzs : z ∈ Set.range G.seam := G.isClosed_range_seam.mem_of_tendsto hkz
    ((hy.filter_mono hk).mono fun a ⟨_, ha⟩ => ⟨_, ha.symm⟩)
  obtain ⟨u, rfl⟩ := hzs
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, -, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨θ, rfl⟩ := exists_eq_map_planeRay A u
  rw [← hΨ0] at hkz
  obtain ⟨ϑ, hϑ, he⟩ := G.polar_cases hε hΨ hΨ0 hPlaw hQlaw k hkz
  have hcase : ∀ᶠ a in k, y a = G.seam (Ray.map A (planeRay (ϑ a))) := by
    have hp : ∀ᶠ a in k, G.collapse (y a) = p := (hy.filter_mono hk).mono fun a ⟨_, ha⟩ => by
      rw [ha, G.collapse_seam]
    rcases he with ⟨r, hr, he⟩ | he | ⟨r, hr, he⟩
    · have hlim := tendsto_inv_smul_extChartAt_sub
        (hP.contMDiffAt.mdifferentiableAt (by simp)) hP0 hA hr hϑ he
      refine absurd (tendsto_nhds_unique (X := EuclideanSpace ℝ (Fin 2)) hlim
        (tendsto_const_nhds.congr' (hp.mono fun a ha => ?_)))
        fun h0 => A.map_ne_zero_iff.2 (polar_one_ne_zero θ) h0
      simp only [ha, sub_self, smul_zero]
      rfl
    · exact he
    · exact absurd (Subtype.ext (tendsto_nhds_unique
        ((tendsto_const_nhds (x := (p : S.surface.carrier))).congr' (hp.mono fun a ha => ha.symm))
        (tendsto_of_eventually_eq_polar hQ.continuous hQ0 hr hϑ.neg he))) G.isGlueingMap.1
  refine congrArg G.seam ?_
  rw [planeRay, Ray.map_apply]
  refine (ray_eq_iff _ _).2 (sameRay_of_tendsto (f := fun a => A (polar 1 (ϑ a)))
    ((A.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp
      ((continuous_polar_one.tendsto θ).comp hϑ)) (hv.mono_left hk) ?_)
  filter_upwards [hy.filter_mono hk, hcase] with a ⟨h, h1⟩ h2
  have h3 := G.injective_seam (h2.symm.trans h1)
  rw [planeRay, Ray.map_apply] at h3
  exact (ray_eq_iff _ _).1 h3

end Glueing

end BordismB.MarkedSurface

end
