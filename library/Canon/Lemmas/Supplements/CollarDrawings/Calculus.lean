/-
Graphical calculus for drawings in a collar.
-/
import Canon.Lemmas.Supplements.CollarDrawings.Cubes
import Canon.Lemmas.Supplements.CollarDrawings.Surface
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.FurtherTheorems.GeneralisedOrbifolds.Calculus

/-!
# Graphical calculus for drawings in a collar

A drawing without lower ends, followed by a second one and by vertical ribbons, is a drawing in a
cube below the vertical ribbons.  So combinations of such drawings in the collar of a bordism vanish
by graphical calculus when their values do.

## Main results

* `Supplements.figure_below_id`: the cube.
* `Supplements.PlaneDisc.isSkeinRelation_collarGraph`: **the relation.**
-/

universe v u

open BordismB CategoryTheory DGGPR Filter FurtherTheorems.GeneralisedOrbifolds MonoidalCategory
  RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C]

theorem openPart_sup (F G : Figure C) : openPart (F ⊔ G) = openPart F ⊔ openPart G :=
  Prod.ext (sep_union ..) rfl

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A drawn figure moved by a change of heights lies in the open cube. -/
theorem openPart_map_heightMap {A B : Boundary C} (D : Diagram A B) {h : ℝ → ℝ}
    (hh : ∀ t, h t ∈ Ioo (0 : ℝ) 1) :
    openPart (D.figure.map (heightMap h)) = D.figure.map (heightMap h) := by
  refine Prod.ext (sep_eq_self_iff_mem_true.2 ?_) rfl
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)).1, hh _⟩

variable {X Y : FreeMonoidalCategory (C × Bool)}

/-- On the halves of a drawing, an affine change of heights is the exchange of two retractions. -/
theorem map_squeeze_heightMap {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ t ∈ Ioo (-ε) (1 + ε), h t = 1 / 4 + t * (3 / 4 - 1 / 4)) (hd : ContDiff ℝ ∞ h)
    (T : RibbonDiagramB C X Y) (top : Bool) :
    (T.figure.map (squeeze top)).map (heightMap h) =
      (T.figure.map (squeeze !top)).map (squeeze top) := by
  obtain ⟨D, hD⟩ := T.isDrawn
  have hs : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
    (contDiff_squeeze top).differentiable (by simp)
  rw [Figure.map_map (hs _) ((contDiff_heightMap hd).differentiable (by simp)),
    Figure.map_map (hs _) (hs _), ← hD]
  have key : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Ioo (-ε) (1 + ε) →
      (heightMap h ∘ squeeze top) p = (squeeze top ∘ squeeze !top) p := fun p hp => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show h ((level top + p.2.2) / 2) = (level top + (level (!top) + p.2.2) / 2) / 2
    rw [hh _ (by cases top <;> simp only [level, if_true, Bool.false_eq_true, if_false, mem_Ioo] <;>
      constructor <;> linarith [hp.1, hp.2])]
    cases top <;> simp only [level, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true,
      if_false] <;> ring
  have hmem : ∀ p ∈ D.support, p.2.2 ∈ Ioo (-ε) (1 + ε) := fun p hp =>
    have h := (D.mem_openSquare_and_mem_Icc_of_mem_support hp).2
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have ho : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-ε) (1 + ε)} := isOpen_Ioo.preimage (by fun_prop)
  refine Figure.map_congr (fun z hz => ?_) fun w hw q =>
    key _ (hmem _ (D.apply_mem_support_of_mem_figure hw q))
  filter_upwards [ho.mem_nhds (hmem _ (D.fst_mem_support_of_mem_figure hz))] with p hp using
    key p hp

/-- A drawing `P` without lower ends, with a drawing `U` and vertical ribbons above it, is the
drawing `P ≫ U` in a cube below the vertical ribbons. -/
theorem figure_below_id {h : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ t ∈ Ioo (-ε) (1 + ε), h t = 1 / 4 + t * (3 / 4 - 1 / 4)) (hd : ContDiff ℝ ∞ h)
    (P : RibbonDiagramB C FreeMonoidalCategory.unit X) (U : RibbonDiagramB C X Y) :
    (((RibbonDiagramB.id _).comp P).comp (U.comp (.id Y))).figure =
      ((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true) ⊔
        (P.comp U).figure.map (heightMap h) := by
  have h₀ : (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB C _ _).figure = ⊥ :=
    Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
  show ((RibbonDiagramB.id _).figure.map (squeeze false) ⊔ P.figure.map (squeeze true)).map
      (squeeze false) ⊔ (U.figure.map (squeeze false) ⊔ (RibbonDiagramB.id Y).figure.map
        (squeeze true)).map (squeeze true) =
    _ ⊔ (P.figure.map (squeeze false) ⊔ U.figure.map (squeeze true)).map (heightMap h)
  rw [h₀, (Figure.map_eq_bot_iff _ _).2 rfl, bot_sup_eq, Figure.map_sup, Figure.map_sup,
    map_squeeze_heightMap hε hh hd, map_squeeze_heightMap hε hh hd, Bool.not_false, Bool.not_true,
    ← sup_assoc, sup_comm]

/-- **Graphical calculus in a collar.** -/
theorem PlaneDisc.isSkeinRelation_collarGraph {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (L : ExtendedSurface) (d : PlaneDisc L.surface)
    (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface) {m : ℝ} (hm : 0 < m) {n : ℕ}
    {X : Fin n → FreeMonoidalCategory (C × Bool)} (c : Fin n → k)
    (P : ∀ i, RibbonDiagramB C FreeMonoidalCategory.unit (X i)) (U : ∀ i, RibbonDiagramB C (X i) Y)
    (H : Fin n → Diagram Boundary.empty (RibbonDiagramB.boundary Y))
    (hH : ∀ i, (H i).figure = (((RibbonDiagramB.id _).comp (P i)).comp ((U i).comp (.id Y))).figure)
    (h : ∑ i, c i • ((P i).comp (U i)).eval θ = 0) :
    IsSkeinRelation θ c fun i => collarGraph L d W hm (H i) := by
  obtain ⟨h, hs, hpos, hI, ε, hε, hh⟩ := exists_affineHeights (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hc := isLayerChart_collar L d W hm
  choose D hD using fun i => ((P i).comp (U i)).isDrawn
  have hfig : ∀ i, openPart (H i).figure = openPart (((RibbonDiagramB.id Y).figure.map
      (squeeze true)).map (squeeze true)) ⊔ (D i).figure.map (heightMap h) := fun i => by
    rw [hH, figure_below_id hε hh hs, openPart_sup, ← hD, openPart_map_heightMap _ hI]
  obtain ⟨DY, hDY⟩ := (RibbonDiagramB.id Y).isDrawn
  have hempty : (((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true)).2 = ∅ :=
    (congrArg _ (image_empty _)).trans (image_empty _)
  have key := fun i => hc.part_image_sup ((contDiff_heightMap hs).differentiable (by simp))
    (fun p => hI p.2.2) (D i).figure_subset_cube.1
    (by
      rintro w hw _ ⟨q, rfl⟩
      exact interior_subset (openCube_subset_interior_cube ((D i).figure_subset_cube.2 w hw q)))
    (G := openPart (((RibbonDiagramB.id Y).figure.map (squeeze true)).map (squeeze true)))
    (fun z hz => openCube_subset_layer hz.2) (fun w hw => (hempty.le hw).elim)
    (fun z hz ⟨u, hu, e⟩ => by
      obtain ⟨DU, hDU⟩ := (U i).isDrawn
      have hz' : z.1.2.2 ≤ 3 / 4 := by
        rw [← e]
        refine ((strictMono_of_deriv_pos hpos).monotone (mem_Icc_space_iff.1 hu).2.2.2).trans ?_
        rw [hh 1 ⟨by linarith, by linarith⟩]
        norm_num
      have h₁ := DU.mem_map_slab_of_mem_map_squeeze_true DY (hDY ▸ hz.1) hz'
      rw [hDU, show (((U i).figure.map (squeeze false)).map (squeeze true)) = _ from
        (map_squeeze_heightMap hε hh hs (U i) true).symm] at h₁
      rw [hD]
      exact (Figure.map_sup _ _ _).ge.1 (Or.inr h₁))
    (fun w hw => (hempty.le hw).elim)
  refine ⟨_, _, _, D, fun i => (P i).comp (U i), hc.isOrientedCube (contDiff_heightMap hs)
    (fun p => hI p.2.2) (fun p => preservesAt_heightMap (hs.differentiable (by simp) _) (hpos _))
    (heightMap_injective (strictMono_of_deriv_pos hpos).injective), fun i j => ?_, fun i => ?_,
    fun i => ⟨D i, .refl _, hD i⟩, ‹_›⟩
  · show ManifoldFigure.part (collarGraph L d W hm (H i)).figure _ =
      ManifoldFigure.part (collarGraph L d W hm (H j)).figure _
    rw [figure_collarGraph, figure_collarGraph, hfig, hfig]
    exact (key i).2.trans (key j).2.symm
  · show ManifoldFigure.part (collarGraph L d W hm (H i)).figure _ = _
    rw [figure_collarGraph, hfig]
    exact (key i).1

end Supplements

end
