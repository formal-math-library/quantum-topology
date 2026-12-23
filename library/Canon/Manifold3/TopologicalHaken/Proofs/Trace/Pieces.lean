/-
A smooth structure in which the pieces of a triangulation are smooth.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Smooth pieces of a triangulation

A triangulated closed 3-manifold has a smooth structure and a subdivision of the triangulation on
each closed simplex of which every smooth function is the restriction of one that is smooth near
the simplex.

## Main results

* `NormalSurfaces.Haken.exists_smoothStructure_pieces`
-/

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

/-- A finite triangulation of a 3-manifold has a subdivision and a smooth structure in which a
smooth function is near each point of a simplex the restriction of a smooth function, whose
differential vanishes where that of the function does. -/
theorem exists_smoothStructure_pieces {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {f : E → M}
    (hbij : BijOn f K.space univ) (hcont : ContinuousOn f K.space) :
    ∃ (cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (R : SimplicialComplex ℝ E),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs ∧ R.faces.Finite ∧ R.space = K.space ∧
      (∀ σ ∈ R.faces, ∃ s ∈ K.faces, convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)) ∧
      (letI := cs
       ∀ h : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h → ∀ σ ∈ R.faces,
        ∀ x ∈ convexHull ℝ (σ : Set E), ∃ G : E → ℝ, ∃ V ∈ 𝓝 x,
          (∀ y ∈ V, ContDiffAt ℝ ∞ G y) ∧ EqOn G (h ∘ f) (V ∩ convexHull ℝ (σ : Set E)) ∧
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f x) = 0 → fderiv ℝ G x = 0)) := by
  classical
  have hconts : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)) := fun s hs =>
    hcont.mono (K.convexHull_subset_space hs)
  obtain ⟨R, W, P, -, hR, hWf, hWw, -⟩ := exists_vertexMaps hbij hconts
    (fun C _ => hK.subset fun s hs => hs.1) fun p =>
      exists_halfSpace_chart_of_mem_manifoldInterior
        (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M) ▸ mem_univ p)
  obtain ⟨cs, hcs, -, hchart⟩ := P.exists_smoothStructure fun _ => 1
  refine ⟨cs, R, hcs, ?_, hR.1, hR.2.1, ?_⟩
  · refine (hK.biUnion fun s hs => hR.2.2 s hs).subset fun σ hσ => ?_
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    exact mem_biUnion hs ⟨hσ, hσs⟩
  let := cs
  intro h hh σ hσ x hx
  obtain ⟨t, ht, hσt, htc⟩ := P.exists_tetrahedron (hWf.symm ▸ hσ)
  rw [hWf] at ht
  obtain ⟨A, hA, -⟩ := exists_affineWeights ht
  have hwt : ∀ y ∈ convexHull ℝ (σ : Set E), W.wt t (f y) = A y ∧ f y ∈ W.closedFace t := by
    intro y hy
    have hyt : y ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hσt) hy
    have hyR := R.convexHull_subset_space ht hyt
    refine ⟨funext fun u => (hWw u y hyR).trans (hA y hyt u).symm, fun u hu => ?_⟩
    by_contra hut
    have := W.mem_carrier.1 hu
    rw [hWw u y hyR, (bary_spec ht hyt).2.1 u hut] at this
    exact lt_irrefl _ this
  obtain ⟨χ, hχ, hxχ, hreg, -⟩ := hchart (f x)
  obtain ⟨G₀, hG₀, -, he⟩ := hreg t (hWf.symm ▸ ht) htc (hwt x hx).2
  rw [(hwt x hx).1] at hG₀
  have hG₀x : G₀ (A x) = χ (f x) :=
    (hwt x hx).1 ▸ (he.self_of_nhdsWithin (hwt x hx).2).symm
  have hχmax := IsManifold.subset_maximalAtlas (I := 𝓡 3) (n := ∞) hχ
  have hsm : ContDiffOn ℝ ∞ (h ∘ χ.symm) χ.target :=
    contMDiffOn_iff_contDiffOn.1
      (hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hχmax))
  have hcx : ContinuousAt (fun y => G₀ (A y)) x :=
    hG₀.self_of_nhds.continuousAt.comp A.continuous.continuousAt
  -- where the extension is smooth
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun y => h (χ.symm (G₀ (A y)))) y := by
    filter_upwards [A.continuous.continuousAt.eventually hG₀,
      hcx (χ.open_target.mem_nhds
        (show G₀ (A x) ∈ χ.target from hG₀x ▸ χ.map_source hxχ))] with y hy hyT
    exact ContDiffAt.comp (g := h ∘ χ.symm) y (hsm.contDiffAt (χ.open_target.mem_nhds hyT))
      (hy.comp y A.contDiff.contDiffAt)
  have hσR : convexHull ℝ (σ : Set E) ⊆ K.space := hR.1 ▸ R.convexHull_subset_space hσ
  have hnear : ∀ᶠ y in 𝓝[convexHull ℝ (σ : Set E)] x,
      f y ∈ χ.source ∧ χ (f y) = G₀ (A y) := by
    have htend : Tendsto f (𝓝[convexHull ℝ (σ : Set E)] x) (𝓝[W.closedFace t] f x) :=
      tendsto_nhdsWithin_iff.2 ⟨(hcont.mono hσR) x hx,
        eventually_nhdsWithin_of_forall fun y hy => (hwt y hy).2⟩
    filter_upwards [htend.eventually (nhdsWithin_le_nhds (χ.open_source.mem_nhds hxχ)),
      htend.eventually he, self_mem_nhdsWithin] with y h1 h2 h3
    exact ⟨h1, by rw [h2, (hwt y h3).1]⟩
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
  refine ⟨fun y => h (χ.symm (G₀ (A y))), _, Filter.inter_mem hU hev, fun y hy => hy.2,
    fun y hy => ?_, fun h0 => ?_⟩
  · obtain ⟨hys, hye⟩ := hUs ⟨hy.1.1, hy.2⟩
    show h (χ.symm (G₀ (A y))) = h (f y)
    rw [← hye, χ.left_inv hys]
  · have hd : fderiv ℝ (h ∘ χ.symm) (χ (f x)) = 0 := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp _
        (by rw [χ.left_inv hxχ]; exact hh.mdifferentiableAt (by simp))
        ((contMDiffOn_symm_of_mem_maximalAtlas hχmax).contMDiffAt
          (χ.open_target.mem_nhds (χ.map_source hxχ)) |>.mdifferentiableAt (by simp)),
        χ.left_inv hxχ, h0]
      exact ContinuousLinearMap.zero_comp _
    have hin : DifferentiableAt ℝ (fun y => G₀ (A y)) x :=
      (hG₀.self_of_nhds.differentiableAt (by simp)).comp x A.differentiableAt
    have hout : DifferentiableAt ℝ (h ∘ χ.symm) (G₀ (A x)) :=
      (hsm.contDiffAt (χ.open_target.mem_nhds (hG₀x ▸ χ.map_source hxχ))).differentiableAt
        (by simp)
    show fderiv ℝ ((h ∘ χ.symm) ∘ fun y => G₀ (A y)) x = 0
    rw [fderiv_comp x hout hin, hG₀x, hd, ContinuousLinearMap.zero_comp]

end NormalSurfaces.Haken
