import Canon.Lemmas.Analysis.Convex.BoundaryCollar
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# Collars of framed points exist

A piece of a framed point of a manifold with boundary which lies in the domain of a chart has a
collar in that chart, in the sense of `Skein.IsChartCollar`.  Read in the chart, the piece is an
embedded arc in the range of the model with corners, a convex set, and consists of boundary
points, so it does not meet the interior of the range.  The collar is the cone over the arc with
apex an interior point of the range, cut near the arc
(`Convex.exists_collar_of_boundary_arc`).

## Main result

* `Skein.exists_isChartCollar`: a collar of the piece `[c, d]` of the framed point `ξ i` in the
  chart at `x₀`, for every piece in the domain of the chart.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **Collars of framed points exist.**  A piece `[c, d]`, `c < d`, of a framed point `ξ i` of
the manifold `W` which lies in the domain of the chart at `x₀` has a collar in that chart: a map
`G` of the rectangle `[0, 1] × [c, d]` into the model vector space which starts on the piece read
in the chart, is smooth, injective and immersed with values in the image of the chart, consists
of interior points of the model for `s > 0`, and leaves the boundary strictly inward. -/
theorem exists_isChartCollar {k : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I univ ξ) (i : Fin k) (x₀ : W) {c d : ℝ} (hcd : c < d) (hc : -1 ≤ c)
    (hd : d ≤ 1) (hs : ∀ t ∈ Icc c d, ξ i t ∈ (chartAt H x₀).source) :
    ∃ G : ℝ × ℝ → E, IsChartCollar I ξ i x₀ c d G := by
  obtain ⟨p, hp⟩ := I.nonempty_interior
  have hsub : Icc c d ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hc hd
  -- the arc in the chart
  have hγm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => extChartAt I x₀ (ξ i t)) (Icc c d) :=
    (contMDiffOn_extChartAt (I := I) (x := x₀)).comp ((hξ.1 i).mono hsub) hs
  have hγ : ContDiffOn ℝ ∞ (fun t => extChartAt I x₀ (ξ i t)) (Icc c d) :=
    contMDiffOn_iff_contDiffOn.1 hγm
  have hγ' : ∀ t ∈ Icc c d,
      derivWithin (fun t => extChartAt I x₀ (ξ i t)) (Icc c d) t ≠ 0 := by
    intro t ht h0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc c d) t :=
      (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
    have hξd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) t :=
      (hξ.1 i t (hsub ht)).mdifferentiableWithinAt (by simp)
    have hsubd : mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc c d) t =
        mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) t := mfderivWithin_subset hsub hu hξd
    have he : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x₀) (ξ i t) :=
      mdifferentiableAt_extChartAt (hs t ht)
    have hcomp := mfderiv_comp_mfderivWithin (I'' := 𝓘(ℝ, E)) t he (hξd.mono hsub) hu
    rw [mfderivWithin_eq_fderivWithin, hsubd] at hcomp
    apply hξ.2.1 i t (hsub ht)
    have hinv := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := ξ i t)
      (by rw [extChartAt_source]; exact hs t ht)
    have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
    exact ContinuousLinearMap.ext_ring
      (hinv.injective ((h1.symm.trans h0).trans (map_zero _).symm))
  have hinj : InjOn (fun t => extChartAt I x₀ (ξ i t)) (Icc c d) := by
    intro t ht t' ht' h
    have h1 := (extChartAt I x₀).injOn (by rw [extChartAt_source]; exact hs t ht)
      (by rw [extChartAt_source]; exact hs t' ht') h
    exact (hξ.2.2.1 i i t (hsub ht) t' (hsub ht') h1).2
  have hmem : ∀ t ∈ Icc c d, extChartAt I x₀ (ξ i t) ∈ range I := fun t _ => mem_range_self _
  have hO : IsOpen (I.symm ⁻¹' (chartAt H x₀).target) :=
    (chartAt H x₀).open_target.preimage I.continuous_symm
  have hγO : ∀ t ∈ Icc c d, extChartAt I x₀ (ξ i t) ∈ I.symm ⁻¹' (chartAt H x₀).target := by
    intro t ht
    rw [mem_preimage, extChartAt_coe, Function.comp_apply, I.left_inv]
    exact (chartAt H x₀).map_source (hs t ht)
  have hbd : ∀ t ∈ Icc c d, extChartAt I x₀ (ξ i t) ∉ interior (range I) := by
    intro t ht hint
    have h1 : ξ i t ∈ I.boundary W := by
      have h := hξ.2.2.2 i t (hsub ht)
      rwa [regionBoundary_univ_eq_boundary] at h
    have h2 : I.IsInteriorPoint (ξ i t) := by
      rw [I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) (hs t ht),
        OpenPartialHomeomorph.extend_target, interior_inter, hO.interior_eq]
      exact ⟨hγO t ht, hint⟩
    exact (I.disjoint_interior_boundary (M := W)).le_bot ⟨h2, h1⟩
  obtain ⟨G, hG1, hG2, hG3, hG4, hG5, hG6, hG7⟩ :=
    I.convex_range.exists_collar_of_boundary_arc hp hcd hγ hγ' hinj hmem hbd hO hγO
  refine ⟨G, ⟨hcd, hc, hd, hs, hG1, hG2, fun q hq => ?_, hG4, hG5, hG6, fun t ht =>
    ⟨1, one_pos, by rw [one_smul]; exact hG7 t ht⟩⟩⟩
  rw [extChartAt_target]
  exact hG3 q hq

end Skein
