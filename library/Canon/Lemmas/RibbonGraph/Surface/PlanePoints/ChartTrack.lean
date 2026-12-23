/-
Strands of framed points moving along affine frames inside an embedded plane.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Embedding
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.JetFigure
import Canon.Lemmas.RibbonGraph.Surface.LevelStack

/-!
# Moving frames inside an embedded plane

A path of affine frames followed by an embedded plane is an isotopy of embedded planes. The strand
that it traces on a framed point is the image of the strand of the plane, and depends only on the
framed centres along the path.

## Main statements

* `RibbonGraphB.PlaneEmbedding.isEmbeddingIsotopy_frame`: the isotopy.
* `RibbonGraphB.PlaneEmbedding.figure_map_mapLevel`: the image of the strand.
* `RibbonGraphB.PlaneEmbedding.figure_frame_congr`: only the framed centres matter.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

namespace PlaneEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  (χ : PlaneEmbedding N) {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u)
  (hne : ∀ t ∈ Icc (0 : ℝ) 1, (u t).2 ≠ 0)

include hu hne in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A path of frames followed by an embedded plane is an isotopy inside its range. -/
theorem isEmbeddingIsotopy_frame :
    IsEmbeddingIsotopy (fun t p => χ.toFun (planeFrame (u t) p)) (⊤ : Opens (ℝ × ℝ)) χ.range where
  contMDiff := χ.contMDiff.comp (isEmbeddingIsotopy_planeFrame hu hne).contMDiff
  mapsTo _ _ _ _ := χ.mem_range _
  injOn t ht := (χ.injective.comp (injective_planeFrame (hne t ht))).injOn
  det_pos t ht p _ := (χ.frame (hne t ht)).det_pos p

variable [IsOrientedAtlas N]

/-- The image of the strand of the plane is the strand of the composite isotopy. -/
theorem figure_map_mapLevel {c : ℝ → ℝ} {t₀ t₁ : ℝ} (hL : IsLevelChange c id t₀ t₁)
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) :
    (((SurfaceDiagram.verticals X).mapLevel (isEmbeddingIsotopy_planeFrame hu hne) hL).map
        χ.toFun χ.range χ.contMDiff (fun p _ => χ.mem_range p) χ.injective.injOn
        fun p _ => χ.det_pos p).figure =
      ((SurfaceDiagram.verticals X).mapLevel (χ.isEmbeddingIsotopy_frame hu hne) hL).figure := by
  have hχ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (levelMap (fun _ : ℝ => χ.toFun) (fun _ => (0 : ℝ)) id) :=
    contMDiff_levelMap (χ.contMDiff.comp contMDiff_snd) contDiff_const contDiff_id
  rw [SurfaceDiagram.figure_map,
    SurfaceFigure.map_eq_across (f := fun _ : ℝ => χ.toFun) (t := (0 : ℝ)) _
      fun p => χ.contMDiff.mdifferentiableAt (by simp),
    SurfaceDiagram.figure_mapLevel, SurfaceDiagram.figure_mapLevel,
    SurfaceFigure.across_comp _ (fun _ _ => hχ.mdifferentiableAt (by simp))
      fun _ _ => (contMDiff_levelMap (isEmbeddingIsotopy_planeFrame hu hne).contMDiff
        hL.contDiff_time hL.contDiff_height).mdifferentiableAt (by simp)]
  rfl

include hu hne in
/-- Strands with the same framed centres at every height have the same figure. -/
theorem figure_frame_congr (χ' : PlaneEmbedding N) {u' : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hu' : ContDiff ℝ ∞ u') (hne' : ∀ t ∈ Icc (0 : ℝ) 1, (u' t).2 ≠ 0) {c c' : ℝ → ℝ}
    {t₀ t₁ t₀' t₁' : ℝ} (hL : IsLevelChange c id t₀ t₁) (hL' : IsLevelChange c' id t₀' t₁')
    {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C} {a : C × Bool}
    (hX : X.pts = {((⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a)})
    (h : ∀ s, tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ.toFun
        (⟨(u (c s)).1, (u (c s)).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) χ'.toFun
        (⟨(u' (c' s)).1, (u' (c' s)).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :
    ((SurfaceDiagram.verticals X).mapLevel (χ.isEmbeddingIsotopy_frame hu hne) hL).figure =
      ((SurfaceDiagram.verticals X).mapLevel
        (χ'.isEmbeddingIsotopy_frame hu' hne') hL').figure := by
  have key : ∀ s, (χ.frame (hne _ (hL.time_mem s))).framed =
      (χ'.frame (hne' _ (hL'.time_mem s))).framed := fun s =>
    (χ.framed_frame _).trans ((h s).trans (χ'.framed_frame _).symm)
  exact SurfaceDiagram.figure_mapLevel_verticals_congr _ _ hL hL' hX hX
    (fun s => congrArg (·.proj) (key s))
    fun s => congrArg (fun x : TangentBundle 𝓘(ℝ, ℝ × ℝ) N => (x.snd : ℝ × ℝ)) (key s)

end PlaneEmbedding

end RibbonGraphB

end
