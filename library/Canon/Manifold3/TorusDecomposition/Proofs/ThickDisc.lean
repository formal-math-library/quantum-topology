/-
Thick discs from null loops in sigma-compact 3-manifolds.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ThickDisc

/-!
# Thick discs in open 3-manifolds

The loop theorem gives thick discs in every σ-compact smooth 3-manifold without boundary: the
compression chart round the smooth disc needs no compactness, which `Canon.exists_thickDisc`
assumes.

## Main results

* `NormalSurfaces.CompressedTorus.exists_thickDisc`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (exists_smooth_levelDisc_of_map exists_compressionChart_of_levelDisc spaceHalfCharts
  isManifold_spaceHalfCharts boundary_halfSpaceChartedSpace contMDiffOn_spaceHalfCharts
  mfderiv_spaceHalfCharts_apply exists_homeomorph_ball_two)

namespace NormalSurfaces.CompressedTorus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A loop in a regular zero level of a smooth function on an open part of a 3-manifold without
boundary, which bounds a disc in the side `0 ≤ H` and is not null-homotopic after a map `ρ` of the
level, gives a thick disc in the open part that meets the level in the band about its rim, the rim
still not null-homotopic after `ρ`. -/
theorem exists_thickDisc {W : Set M} (hW : IsOpen W) {H : M → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → M} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : M) = F p) {Y : Type*} [TopologicalSpace Y]
    (ρ : C({x // x ∈ W ∧ H x = 0}, Y)) (hnull : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (d : ℂ × ℝ → M) (δ : C(Circle, {x // x ∈ W ∧ H x = 0})), IsOpenEmbedding d ∧
      range d ⊆ W ∧ (∀ p, H (d p) = 0 ↔ ‖p.1‖ = 1) ∧
      (∀ z : Circle, (δ z : M) = d ((z : ℂ), 0)) ∧ ¬ (ρ.comp δ).Nullhomotopic := by
  classical
  let := spaceHalfCharts M
  have := isManifold_spaceHalfCharts M
  have hint : (𝓡∂ 3).interior M = univ := by
    rw [← (𝓡∂ 3).compl_boundary, boundary_halfSpaceChartedSpace (𝓡 3) _, compl_empty]
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hrange, hrim, hdG, hind, hδφ, hδ⟩ :=
    exists_smooth_levelDisc_of_map hW hH hreg hF hFW γ hγ ρ hnull
  have hHO : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H O := hH.mono hOW
  have hφO : ∀ y ∈ range φ, y ∈ O := fun y hy => (hrange.le hy).1
  obtain ⟨c, f, hc, -, hcφ, -, hcO⟩ := exists_compressionChart_of_levelDisc
    (S := {x | x ∈ W ∧ H x = 0}) hO (hint ▸ subset_univ _) (contMDiffOn_spaceHalfCharts hG)
    (contMDiffOn_spaceHalfCharts hHO)
    (fun x hx => ⟨fun hs => hs.2, fun h0 => ⟨hOW hx, h0⟩⟩) hφ hφi hrange hrim
    (fun y hy => by
      obtain ⟨v, hv⟩ := hdG y hy
      exact ⟨_, fun h0 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h0)⟩)
    (fun y hy h0 => by
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v ≠ (0 : ℝ) := by
        by_contra! hall
        exact hreg y (hOW (hφO y hy)) h0 (ContinuousLinearMap.ext hall)
      exact ⟨_, fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hHO (hφO y hy) v).trans h1)⟩)
    (fun y hy h0 => by
      obtain ⟨v, hv0, hv⟩ := hind y hy h0
      exact ⟨_, (mfderiv_spaceHalfCharts_apply hO hHO (hφO y hy) v).symm.trans hv0,
        fun h1 => hv ((mfderiv_spaceHalfCharts_apply hO hG (hφO y hy) v).trans h1)⟩)
  obtain ⟨ψ, hψ1, -, hψiso⟩ := exists_homeomorph_ball_two
  let g : ℝ → ℝ := fun t => (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  let ι : ℂ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun p => ((ψ p.1 : EuclideanSpace ℝ (Fin 2)), g p.2)
  have hι : IsOpenEmbedding ι :=
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding).prodMap
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hsrc : ∀ p, ι p ∈ c.source := fun p => by
    rw [hc.source_eq]
    exact ⟨(ψ p.1).2, (orderIsoIooNegOneOne ℝ p.2).2⟩
  have hmem : ∀ p, c (ι p) ∈ W := fun p => hOW (hcO (c.map_source (hsrc p)))
  let L := Complex.orthonormalBasisOneI.repr
  let toSphere : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun z => ⟨L (z : ℂ),
    mem_sphere_zero_iff_norm.2 ((L.norm_map _).trans (Circle.norm_coe z))⟩, by fun_prop⟩
  refine ⟨fun p => c (ι p), δ.comp toSphere,
    ((hι.toOpenPartialHomeomorph ι).trans c).isOpenEmbedding (by ext p; simp [hsrc p]),
    range_subset_iff.2 hmem, fun p => ?_, fun z => ?_, fun hn => hδ ?_⟩
  · refine Iff.trans ?_ (hψ1 p.1)
    rw [← hc.mem_iff _ (hsrc p)]
    exact ⟨fun h => ⟨hmem p, h⟩, And.right⟩
  · refine (hδφ _).trans ((hcφ _).symm.trans
      (congrArg c (Prod.ext (hψiso z (Circle.norm_coe z)).symm ?_)))
    simp [ι, g, orderIsoIooNegOneOne, Set.codRestrict]
  · let back : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
      ⟨fun u => ⟨L.symm u, mem_sphere_zero_iff_norm.2 (by
        rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.1 u.2)⟩, by fun_prop⟩
    convert hn.comp_left back using 1
    exact ContinuousMap.ext fun u => congrArg (ρ.comp δ) (Subtype.ext (L.apply_symm_apply u).symm)

end NormalSurfaces.CompressedTorus

end
