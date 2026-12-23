import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# The boundary of a piece runs along the cuts

Where a boundary point of a piece lies over an interior point, a function that is constant on the
cuts nearby has no derivative along the boundary of the piece.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- A function constant on the cuts near the image of a boundary point has no derivative along the
boundary of the piece there. -/
theorem mfderiv_mfderiv_proj_eq_zero {k : Fin G.numPieces} {z : (G.piece k).punctured}
    (hz : (𝓡∂ 2).IsBoundaryPoint z) (hi : (𝓡∂ 2).IsInteriorPoint (G.proj k z))
    {φ : S.punctured → ℝ} (hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) φ (G.proj k z))
    (hφ : ∀ᶠ y in 𝓝 (G.proj k z), y ∉ G.offCut → φ y = φ (G.proj k z))
    (w : EuclideanSpace ℝ (Fin 2)) (hw : w 0 = 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ) φ (G.proj k z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z w) = (0 : ℝ) := by
  have hp : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z :=
    (G.proj_contMDiff k).mdifferentiableAt (by simp)
  set Φ := φ ∘ G.proj k
  set e := extChartAt (𝓡∂ 2) z
  set p := e z
  suffices h : mfderiv (𝓡∂ 2) 𝓘(ℝ) Φ z w = (0 : ℝ) by
    rwa [mfderiv_comp z hd hp] at h
  have hΦ : HasFDerivWithinAt (Φ ∘ e.symm) (mfderiv (𝓡∂ 2) 𝓘(ℝ) Φ z : _ →L[ℝ] ℝ)
      (range (𝓡∂ 2)) p := (hd.comp z hp).hasMFDerivAt.2
  have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
    simpa using HasDerivAt.const_add p ((hasDerivAt_id' (0 : ℝ)).smul_const w)
  have hm : ∀ t : ℝ, p + t • w ∈ range (𝓡∂ 2) ∧ (p + t • w) 0 = 0 := fun t => by
    have h0 : (p + t • w) 0 = 0 := by
      show p 0 + t * w 0 = 0
      rw [show p 0 = 0 from Skein.extChartAt_zero_of_isBoundaryPoint hz, hw, mul_zero, add_zero]
    exact ⟨by rw [range_modelWithCornersEuclideanHalfSpace]; exact h0.ge, h0⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (e.symm (p + t • w)) = Φ z := by
    have hl0 : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝[range (𝓡∂ 2)] p) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hl.continuousAt.tendsto,
        .of_forall fun t => (hm t).1⟩
    have htgt := hl0.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) z)
    have hs : Tendsto (fun t : ℝ => e.symm (p + t • w)) (𝓝 0) (𝓝 z) := by
      have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) z).tendsto.comp
        (hl0.mono_right nhdsWithin_le_nhds))
      rwa [show e.symm p = z from (extChartAt (𝓡∂ 2) z).left_inv (mem_extChartAt_source z)] at this
    have hcont := ((G.proj_contMDiff k).continuous.tendsto z).comp hs
    filter_upwards [htgt, hcont.eventually hφ,
      hcont.eventually ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp) |>.mem_nhds hi)] with t ht h₁ h₂
    refine h₁ fun hoff => ?_
    have hb : (𝓡∂ 2).IsBoundaryPoint (e.symm (p + t • w)) := by
      refine ((𝓡∂ 2).isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ z) ?_).2 ?_
      · simpa [e, extChartAt] using e.map_target ht
      · rw [show ((chartAt (EuclideanHalfSpace 2) z).extend (𝓡∂ 2)) (e.symm (p + t • w)) =
            p + t • w from e.right_inv ht]
        refine ⟨subset_closure ht, fun h => ?_⟩
        have hf : p + t • w ∈ frontier (range (𝓡∂ 2)) := by
          rw [frontier_range_modelWithCornersEuclideanHalfSpace]
          exact (hm t).2.symm
        exact hf.2 (interior_mono (extChartAt_target_subset_range z) h)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h₂ (isBoundaryPoint_proj hb hoff)
  have hc := hΦ.comp_hasDerivWithinAt_of_eq (0 : ℝ) (s := univ)
    hl.hasDerivWithinAt (fun t _ => (hm t).1) (by simp)
  exact (hasDerivWithinAt_univ.1 hc).unique ((hasDerivAt_const (0 : ℝ) (Φ z)).congr_of_eventuallyEq
    hev)

end Canon.SurfaceGluing

end
