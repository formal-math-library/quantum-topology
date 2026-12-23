/-
The cuts of a surface are a wall curve.
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.ArcBands
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.CutBands

/-!
# The cuts of a surface as a wall

The cuts of a gluing of marked surfaces are the zero lines of disjoint bands of lines.

## Main results

* `Links5.isWallCurve_strip`: the line of one level of such a band is a wall curve.
* `Links5.isWallCurve_offCut_compl`: the cuts are a wall curve.
-/

open Set Canon Function
open Canon.Skein (LevelBand)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

section Band

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (b : LevelBand F)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The level is a smooth function on the band. -/
theorem contMDiffOn_level : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ b.level b.range := by
  rintro _ ⟨q, rfl⟩
  exact (contDiff_fst.contMDiff.contMDiffAt.comp _
    (contMDiffAt_invFun b.contMDiff b.isOpenEmbedding (b.bijective_mfderiv q)))
    |>.contMDiffWithinAt

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- In the band the zero line is given by the level. -/
theorem strip_inter_range : b.strip 0 0 ∩ b.range = {z ∈ b.range | b.level z = 0} := by
  ext z
  simp only [mem_inter_iff, b.mem_strip, Icc_self, mem_singleton_iff, mem_ofPred_eq]
  tauto

/-- The zero line of a band of lines is a wall curve. -/
theorem isWallCurve_strip : Skein.IsWallCurve (𝓡∂ 2) (b.strip 0 0) := by
  refine ⟨b.isClosed_strip 0 0, disjoint_left.2 fun x hx hb =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (b.isInteriorPoint (b.strip_subset_range 0 0 hx)) hb, fun x hx => ⟨b.range,
    b.isOpen_range.mem_nhds (b.strip_subset_range 0 0 hx), b.level, contMDiffOn_level b,
    strip_inter_range b, ?_⟩⟩
  rintro _ ⟨-, q, rfl⟩ h0
  have hc := mfderiv_comp q (((contMDiffOn_level b).contMDiffAt
    (b.isOpen_range.mem_nhds ⟨q, rfl⟩)).mdifferentiableAt (by simp))
    ((b.contMDiff q).mdifferentiableAt (by simp))
  rw [show b.level ∘ b.toFun = Prod.fst from funext b.level_toFun, mfderiv_eq_fderiv, fderiv_fst,
    h0] at hc
  exact one_ne_zero (α := ℝ) (DFunLike.congr_fun hc ((1, 0) : ℝ × ℝ))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The zero line of a band of lines is connected. -/
theorem isPreconnected_strip : IsPreconnected (b.strip 0 0) :=
  (isPreconnected_Icc.prod isPreconnected_univ).image _ b.contMDiff.continuous.continuousOn

end Band

variable {S : MarkedSurface} {G : SurfaceGluing S} {b : Fin G.numCuts → LevelBand S.punctured}

/-- The cuts are the zero lines of the bands. -/
theorem offCut_compl_eq (hzero : ∀ c, (b c).strip 0 0 =
    (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner) :
    G.offCutᶜ = ⋃ c, (b c).strip 0 0 := by
  ext x
  simp only [hzero, mem_iUnion, mem_preimage]
  exact ⟨fun h => by simpa [SurfaceGluing.offCut] using h, fun ⟨c, hc⟩ h => h c hc⟩

/-- The cuts are a wall curve of the punctured surface. -/
theorem isWallCurve_offCut_compl (G : SurfaceGluing S) :
    Skein.IsWallCurve (𝓡∂ 2) G.offCutᶜ := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  rw [offCut_compl_eq hzero]
  exact .iUnion (fun c => isWallCurve_strip (b c)) fun c d h =>
    (hb h).mono ((b c).strip_subset_range 0 0) ((b d).strip_subset_range 0 0)

end Links5
