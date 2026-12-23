/-
A drawing beside vertical ribbons in a collar.
-/
import Canon.Lemmas.Supplements.CollarDrawings.Calculus
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# A drawing beside vertical ribbons

A drawing `D` with vertical ribbons on its right, between two other drawings, lies in a box of its
own: there the graph in a collar shows `D`, and outside of it the graph does not depend on `D`.

## Main definitions

* `Supplements.beside A D N`: the drawing.

## Main results

* `Supplements.PlaneDisc.exists_part_collarGraph_beside`: **the box.**
-/

universe v u

open BordismB CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y Z V : FreeMonoidalCategory (C × Bool)}

/-- The drawing `D` beside vertical ribbons, between `A` and `N`, in the upper half of the cube. -/
def beside (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z)) (D : RibbonDiagramB C X Y)
    (N : RibbonDiagramB C (Y.tensor Z) V) : RibbonDiagramB C FreeMonoidalCategory.unit V :=
  (RibbonDiagramB.id _).comp (A.comp ((D.tensor (.id Z)).comp N))

/-- The left half of the cube, with other heights. -/
private def leftBox (h : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  heightMap h (Block.tube (fun _ => Block.lHalf) p)

private theorem leftBox_apply (h : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    leftBox h p = (p.1, p.2.1 / 2, h p.2.2) := by
  simp only [leftBox, heightMap, Block.tube, Block.lHalf, Block.app_rect]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show 0 + 1 * p.1 = p.1
    ring
  · show 0 + 1 / 2 * p.2.1 = p.2.1 / 2
    ring

/-- The rest of the drawing. -/
private def rest (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z))
    (N : RibbonDiagramB C (Y.tensor Z) V) : Figure C :=
  (A.figure.map (squeeze false) ⊔ (N.figure.map (squeeze true)).map (squeeze true)) ⊔
    ((RibbonDiagramB.id Z).figure.map (Block.tube fun _ => Block.rHalf)).map slab

variable {h : ℝ → ℝ} {ε : ℝ}

/-- The place of `D` in the drawing. -/
private theorem squeeze_slab_tube (hh : ∀ t ∈ Ioo (-ε) (1 + ε), h t = 3 / 4 + t * (7 / 8 - 3 / 4))
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (-ε) (1 + ε)) :
    squeeze true (slab (Block.tube (fun _ => Block.lHalf) p)) = leftBox h p := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [leftBox, heightMap, slab_apply, squeeze, level, if_true, Block.tube, hh _ hp]
  ring

private theorem contDiff_leftBox (hd : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (leftBox h) :=
  (contDiff_heightMap hd).comp (Block.contDiff_tube_const _)

private theorem map_place (hε : 0 < ε)
    (hh : ∀ t ∈ Ioo (-ε) (1 + ε), h t = 3 / 4 + t * (7 / 8 - 3 / 4)) (D : RibbonDiagramB C X Y) :
    ((D.figure.map (Block.tube fun _ => Block.lHalf)).map slab).map (squeeze true) =
      D.figure.map (leftBox h) := by
  have hs : Differentiable ℝ slab := contDiff_slab.differentiable (by simp)
  have ht : Differentiable ℝ (Block.tube fun _ => Block.lHalf) :=
    (Block.contDiff_tube_const _).differentiable (by simp)
  obtain ⟨D', hD'⟩ := D.isDrawn
  have hmem : ∀ p ∈ D'.support, p.2.2 ∈ Ioo (-ε) (1 + ε) := fun p hp =>
    have h := (D'.mem_openSquare_and_mem_Icc_of_mem_support hp).2
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have ho : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (-ε) (1 + ε)} := isOpen_Ioo.preimage (by fun_prop)
  rw [Figure.map_map ht hs, Figure.map_map (hs.comp ht)
    ((contDiff_squeeze true).differentiable (by simp)), ← hD']
  refine Figure.map_congr (fun z hz => ?_) fun w hw q =>
    squeeze_slab_tube hh (hmem _ (D'.apply_mem_support_of_mem_figure hw q))
  filter_upwards [ho.mem_nhds (hmem _ (D'.fst_mem_support_of_mem_figure hz))] with p hp using
    squeeze_slab_tube hh hp

/-- The figure of the drawing consists of `D` in the box and of the rest. -/
private theorem figure_beside (hε : 0 < ε)
    (hh : ∀ t ∈ Ioo (-ε) (1 + ε), h t = 3 / 4 + t * (7 / 8 - 3 / 4))
    (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z)) (D : RibbonDiagramB C X Y)
    (N : RibbonDiagramB C (Y.tensor Z) V) :
    (beside A D N).figure = (rest A N).map (squeeze true) ⊔ D.figure.map (leftBox h) := by
  have h₀ : (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB C _ _).figure = ⊥ :=
    Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
  show (RibbonDiagramB.id _).figure.map (squeeze false) ⊔
    (A.comp ((D.tensor (.id Z)).comp N)).figure.map (squeeze true) = _
  rw [h₀, (Figure.map_eq_bot_iff _ _).2 rfl, bot_sup_eq, RibbonDiagramB.figure_comp_comp,
    ← map_place hε hh, ← Figure.map_sup]
  refine congrArg (Figure.map (squeeze true)) ?_
  refine Eq.trans (congrArg₂ (· ⊔ ·) rfl ?_) (sup_assoc _ _ _).symm
  exact (Figure.map_sup _ _ _).trans (sup_comm _ _)

/-- The rest of the drawing meets the box only in ends of ribbons of `D`. -/
private theorem rest_spec (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z))
    (D : RibbonDiagramB C X Y) (N : RibbonDiagramB C (Y.tensor Z) V) :
    (∀ z ∈ (rest A N).1, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        slab (Block.tube (fun _ => Block.lHalf) p) = z.1 →
        z ∈ ((D.figure.map (Block.tube fun _ => Block.lHalf)).map slab).1) ∧
      ∀ w ∈ (rest A N).2, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
        slab (Block.tube (fun _ => Block.lHalf) p) ∉ range w.1 := by
  obtain ⟨-, -, hpt, hsq⟩ := RibbonDiagramB.stack_outer A N
  have hsub : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      slab (Block.tube (fun _ => Block.lHalf) p) ∈ slab '' Icc 0 1 := fun p hp => by
    refine mem_image_of_mem _ ?_
    rw [mem_Icc_space_iff] at hp ⊢
    simp only [Block.tube, Block.lHalf, Block.app_rect]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2⟩
  have hright : ∀ z ∈ (((RibbonDiagramB.id Z).figure.map (Block.tube fun _ => Block.rHalf)).map
      slab).1, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      slab (Block.tube (fun _ => Block.lHalf) p) ≠ z.1 := by
    rintro _ ⟨_, ⟨_, ⟨a, ha, _, _, _, _, _, _, _, rfl⟩, rfl⟩, rfl⟩ p hp e
    have h := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have h₂ := ((RibbonDiagramB.boundary Z).mem_openSquare a ha).2.1
    simp only [slab_apply, Block.tube, Block.lHalf, Block.rHalf, Block.app_rect] at h
    linarith [(mem_Icc_space_iff.1 hp).2.1.2]
  have hempty : (((RibbonDiagramB.id Z).figure.map (Block.tube fun _ => Block.rHalf)).map
      slab).2 = ∅ := (congrArg _ (image_empty _)).trans (image_empty _)
  refine ⟨fun z hz p hp e => ?_, fun w hw p hp h => ?_⟩
  · obtain hz | hz := hz
    · obtain ⟨q, hq | hq, h⟩ := hpt (D.tensor (.id Z)) z hz (e ▸ hsub p hp)
      · exact ⟨q, hq, h⟩
      · exact absurd e (hright _ ⟨q, hq, h⟩ p hp)
    · exact absurd e (hright z hz p hp)
  · obtain hw | hw := hw
    · exact disjoint_left.1 (hsq w hw) h (hsub p hp)
    · exact hempty.le hw

/-- The squares of the rest of the drawing lie in the layer. -/
private theorem rest_mem_layer (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z))
    (N : RibbonDiagramB C (Y.tensor Z) V) :
    ∀ w ∈ (rest A N).2, ∀ q, squeeze true (w.1 q) ∈ layer := by
  obtain ⟨A', hA⟩ := A.isDrawn
  obtain ⟨N', hN⟩ := N.isDrawn
  have hempty : (((RibbonDiagramB.id Z).figure.map (Block.tube fun _ => Block.rHalf)).map slab).2 =
      (∅ : Set _) := (congrArg _ (image_empty _)).trans (image_empty _)
  rintro w ((hw | hw) | hw) q
  · rw [← hA] at hw
    obtain ⟨w₀, hw₀, rfl⟩ := hw
    have h := (A'.figure_subset_cube.2 w₀ hw₀ q).2
    simp only [layer, squeeze, level, if_true, Bool.false_eq_true, if_false, mem_ofPred_eq,
      mem_Ioo, Function.comp_apply] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · rw [← hN] at hw
    obtain ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩ := hw
    have h := (N'.figure_subset_cube.2 w₀ hw₀ q).2
    simp only [layer, squeeze, level, if_true, mem_ofPred_eq, mem_Ioo, Function.comp_apply] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · exact (hempty.le hw).elim

namespace PlaneDisc

variable (L : ExtendedSurface) (d : PlaneDisc L.surface)
  (W : BordismB (DecoratedSurface.empty (C := C)).surface L.surface)

/-- **The box of a drawing beside vertical ribbons**, in the collar of a bordism.  Outside of it
there are no coupons if the other drawings have none. -/
theorem exists_part_collarGraph_beside
    (A : RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor Z))
    (Y V : FreeMonoidalCategory (C × Bool)) :
    ∃ (β : ℝ × ℝ × ℝ → W.carrier)
      (T : RibbonDiagramB C (Y.tensor Z) V → ManifoldFigure C (𝓡∂ (2 + 1)) W.carrier),
      IsOrientedCube W.orientation β ∧
        (∀ N, A.figure.2 = ∅ → N.figure.2 = ∅ → (T N).2 = ∅) ∧
        ∀ (D : RibbonDiagramB C X Y) N (H : Diagram Boundary.empty (RibbonDiagramB.boundary V)),
          H.figure = (beside A D N).figure →
            ManifoldFigure.part (collarGraph L d W one_pos H).figure (β '' Icc 0 1) =
                Figure.image (𝓡∂ (2 + 1)) β D.figure ∧
              ManifoldFigure.part (collarGraph L d W one_pos H).figure (β '' Icc 0 1)ᶜ = T N := by
  obtain ⟨h, hs, hpos, hI, ε, hε, hh⟩ := exists_affineHeights (a := 3 / 4) (b := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  have hc := isLayerChart_collar L d W one_pos
  have hinj : Function.Injective (leftBox h) := fun p q e => by
    rw [leftBox_apply, leftBox_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    exact Prod.ext e₁ (Prod.ext (by linarith) ((strictMono_of_deriv_pos hpos).injective e₃))
  have hplace : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      squeeze true (slab (Block.tube (fun _ => Block.lHalf) p)) = leftBox h p := fun p hp =>
    have h := (mem_Icc_space_iff.1 hp).2.2
    squeeze_slab_tube hh ⟨by linarith [h.1], by linarith [h.2]⟩
  let c := d.collarChart W fun t => 1 * (1 - t)
  let G (N : RibbonDiagramB C (Y.tensor Z) V) : Figure C :=
    openPart ((rest A N).map (squeeze true))
  refine ⟨c ∘ leftBox h, fun N => ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) c (G N))
      (c ∘ leftBox h '' Icc 0 1)ᶜ,
    hc.isOrientedCube (contDiff_leftBox hs) (fun p => hI p.2.2) (fun p => ?_) hinj,
    fun N hA hN => ?_, fun D N H hH => ?_⟩
  · refine (preservesAt_heightMap (hs.differentiable (by simp) _) (hpos _)).comp
      (preservesAt_space_of_det3_pos ?_)
      ((contDiff_heightMap hs).differentiable (by simp) _).mdifferentiableAt
      ((Block.contDiff_tube_const _).differentiable (by simp) _).mdifferentiableAt
    rw [Block.fderiv_tube_const, Block.fderiv_tube_const, Block.fderiv_tube_const,
      Block.det3_linTube, Block.lHalf, Block.det_rect]
    norm_num [det3]
  · refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨⟨_, ⟨w₀, (⟨w₁, hw₁, -⟩ | ⟨_, ⟨w₁, hw₁, -⟩, -⟩) | ⟨_, ⟨w₁, hw₁, -⟩, -⟩, -⟩, -⟩, -⟩
    · exact hA.le hw₁
    · exact hN.le hw₁
    · exact hw₁
  · obtain ⟨D', hD'⟩ := D.isDrawn
    have hfig : openPart H.figure = G N ⊔ D.figure.map (leftBox h) := by
      rw [hH, figure_beside hε hh, openPart_sup]
      refine congrArg (G N ⊔ ·) (Prod.ext (sep_eq_self_iff_mem_true.2 ?_) rfl)
      rintro _ ⟨z, hz, rfl⟩
      have hz' := (D'.mem_openSquare_and_mem_Icc_of_mem_support
        (D'.fst_mem_support_of_mem_figure (hD' ▸ hz))).1
      simp only [leftBox_apply]
      exact ⟨⟨hz'.1, by linarith [hz'.2.1], by linarith [hz'.2.2]⟩, hI _⟩
    obtain ⟨hpt, hsq⟩ := rest_spec A D N
    rw [figure_collarGraph, hfig]
    refine hc.part_image_sup ((contDiff_leftBox hs).differentiable (by simp)) (fun p => hI p.2.2)
      (hD' ▸ D'.figure_subset_cube.1) ?_ (fun z hz => openCube_subset_layer hz.2) ?_ ?_ ?_
    · rintro w hw _ ⟨q, rfl⟩
      exact interior_subset (openCube_subset_interior_cube
        (D'.figure_subset_cube.2 w (hD' ▸ hw) q))
    · rintro _ ⟨w₀, hw₀, rfl⟩ _ ⟨q, rfl⟩
      exact rest_mem_layer A N w₀ hw₀ q
    · rintro _ ⟨⟨z, hz, rfl⟩, -⟩ ⟨p, hp, e⟩
      rw [← map_place hε hh]
      exact ⟨z, hpt z hz p hp (squeeze_injective true ((hplace p hp).trans e)), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ ⟨p, hp, e⟩
      exact hsq w hw p hp ⟨q, (squeeze_injective true ((hplace p hp).trans e)).symm⟩

end PlaneDisc

end Supplements

end
