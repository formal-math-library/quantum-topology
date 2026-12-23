/-
Expressions that draw the ways of moving points.
-/
import Canon.Lemmas.Supplements.CollarDrawings.TwoPoints
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.TubeAlgebra

/-!
# Expressions that draw motions

## Main definitions

* `RefinedNotions.PunctureMotions.IsMotion`: an expression draws the ways of moving points.

## Main results

* `RefinedNotions.PunctureMotions.isMotion_id`, `isMotion_crossing`, `isMotion_struct`,
  `IsMotion.tensor`, `IsMotion.comp_id`: such expressions.
-/

universe v u

open CategoryTheory Supplements MonoidalCategory RibbonDiagramB RibbonGraphB Set
open scoped ContDiff

noncomputable section

namespace RefinedNotions.PunctureMotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y X' Y' : FreeMonoidalCategory (C × Bool)}

/-- The expression draws the ways of moving points, from the points of one row to those of the
other. -/
def IsMotion (T : RibbonDiagramB C X Y) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (P : ℝ → κ → Block) (A : κ → Boundary C), Block.IsPath P ∧
    (boundary X).pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts ∧
    (boundary Y).pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts ∧
      T.figure = ⨆ j, (A j).tubeFigure fun t => P t j

theorem isMotion_id (X : FreeMonoidalCategory (C × Bool)) :
    IsMotion (RibbonDiagramB.id X : RibbonDiagramB C X X) :=
  ⟨Fin 1, inferInstance, fun _ _ => Block.one, fun _ => boundary X,
    Block.isPath_const Block.isConfig_one, Boundary.pts_eq_iUnion_one _,
    Boundary.pts_eq_iUnion_one _, ((boundary X).tubeFigure_one.symm).trans iSup_const.symm⟩

theorem isMotion_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
    IsMotion (RibbonDiagramB.crossing X Y : RibbonDiagramB C _ _) := by
  refine ⟨Fin 2, inferInstance, _, ![boundary X, boundary Y], Block.isPath_braid, ?_, ?_,
    Boundary.braidFigure_eq_iSup _ _⟩
  · simp only [Block.slide3_zero]
    exact Boundary.tensor_pts_eq_iUnion _ _
  · simp only [Block.slide3_one]
    exact Boundary.tensor_pts_eq_iUnion' _ _

/-- A rebracketing slides the points of a row straight to their new places. -/
theorem isMotion_struct (s : X ⟶ Y) :
    IsMotion (RibbonDiagramB.struct s : RibbonDiagramB C X Y) := by
  have he := ends_eq_of_hom s
  obtain ⟨n, hn⟩ : ∃ n, (ends X).length = n := ⟨_, rfl⟩
  have hpX : (places X).length = n := (length_places X).trans hn
  have hpY : (places Y).length = n := by rw [length_places Y, ← he, hn]
  let c : Fin n → Block := fun j => (places X)[j.1]'(hpX ▸ j.2)
  let c' : Fin n → Block := fun j => (places Y)[j.1]'(hpY ▸ j.2)
  let A : Fin n → Boundary C := fun j => point ((ends X)[j.1]'(hn ▸ j.2))
  have hpts (Z : FreeMonoidalCategory (C × Bool)) (hZ : (places Z).length = n)
      (hl : ends Z = ends X) : (boundary Z).pts =
        ⋃ j : Fin n, Boundary.movePt ((places Z)[j.1]'(hZ ▸ j.2)) '' (A j).pts := by
    rw [boundary_pts_eq Z, hl]
    refine (iSup_mem_list_eq_iSup_fin ((places Z).zip (ends X))
      (by rw [List.length_zip, hZ, hn, min_self])
      (fun z => Boundary.movePt z.1 '' (point z.2).pts)).trans ?_
    simp only [List.getElem_zip]
    rfl
  refine ⟨Fin n, inferInstance, fun t j => Block.slide (c j) (c' j) t, A,
    Block.isPath_slide fun u hu => Block.isConfig_segment
      (fun j => isRect_of_mem_places X _ (List.getElem_mem _))
      (fun j => isRect_of_mem_places Y _ (List.getElem_mem _)) (fun i j hij => ?_) hu, ?_, ?_, ?_⟩
  · have hX := List.pairwise_iff_getElem.1 (pairwise_places X)
    have hY := List.pairwise_iff_getElem.1 (pairwise_places Y)
    rcases lt_or_gt_of_ne hij with h | h
    exacts [⟨0, hX i.1 j.1 _ _ h, hY i.1 j.1 _ _ h⟩, ⟨1, hX j.1 i.1 _ _ h, hY j.1 i.1 _ _ h⟩]
  · simp only [Block.slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact hpts X hpX rfl
  · simp only [Block.slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    exact hpts Y hpY he.symm
  · refine (iSup_mem_list_eq_iSup_fin (((places X).zip (places Y)).zip (ends X))
      (by rw [List.length_zip, List.length_zip, hpX, hpY, hn, min_self, min_self])
      (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2))).trans ?_
    simp only [List.getElem_zip]
    rfl

/-- Two paths of blocks side by side. -/
theorem isPath_sum {κ κ' : Type} [Fintype κ] [Fintype κ'] {P : ℝ → κ → Block}
    {P' : ℝ → κ' → Block} (hP : Block.IsPath P) (hP' : Block.IsPath P') :
    Block.IsPath fun t => Sum.elim (fun j => Block.lHalf.comp (P t j))
      fun j => Block.rHalf.comp (P' t j) where
  contDiff := contDiff_pi.2 (by
    rintro (j | j)
    exacts [Block.contDiff_comp contDiff_const (contDiff_pi.1 hP.contDiff j),
      Block.contDiff_comp contDiff_const (contDiff_pi.1 hP'.contDiff j)])
  isConfig t := by
    obtain ⟨h1, h2, h3⟩ := Block.isConfig_halves
    obtain ⟨p1, p2, p3⟩ := hP.isConfig t
    obtain ⟨q1, q2, q3⟩ := hP'.isConfig t
    have hl : Function.Injective Block.lHalf.app := Block.app_injective (h1 0).ne'
    have hr : Function.Injective Block.rHalf.app := Block.app_injective (h1 1).ne'
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, Block.det_comp]
      exacts [mul_pos (h1 0) (p1 j), mul_pos (h1 1) (q1 j)]
    · rintro (j | j) x hx <;> simp only [Sum.elim_inl, Sum.elim_inr, Block.app_comp]
      exacts [h2 0 _ (p2 j x hx), h2 1 _ (q2 j x hx)]
    · rintro (i | i) (j | j) hij x hx y hy <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Block.app_comp]
      · exact fun h => p3 i j (fun h => hij (h ▸ rfl)) x hx y hy (hl h)
      · exact h3 0 1 (by decide) _ (p2 i x hx) _ (q2 j y hy)
      · exact h3 1 0 (by decide) _ (q2 i x hx) _ (p2 j y hy)
      · exact fun h => q3 i j (fun h => hij (h ▸ rfl)) x hx y hy (hr h)
  const_near := by
    obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
    obtain ⟨δ', hδ', h0', h1'⟩ := hP'.const_near
    refine ⟨min δ δ', lt_min hδ hδ', fun t ht => ?_, fun t ht => ?_⟩
    · rw [h0 t (ht.trans (min_le_left _ _)), h0' t (ht.trans (min_le_right _ _))]
    · rw [h1 t (by linarith [min_le_left δ δ']), h1' t (by linarith [min_le_right δ δ'])]

/-- **Motions side by side.** -/
theorem IsMotion.tensor {T : RibbonDiagramB C X Y} {T' : RibbonDiagramB C X' Y'} (h : IsMotion T)
    (h' : IsMotion T') : IsMotion (T.tensor T') := by
  obtain ⟨κ, _, P, A, hP, hX, hY, hT⟩ := h
  obtain ⟨κ', _, P', A', hP', hX', hY', hT'⟩ := h'
  have hpts (Z Z' : FreeMonoidalCategory (C × Bool)) (t : ℝ)
      (hZ : (boundary Z).pts = ⋃ j, Boundary.movePt (P t j) '' (A j).pts)
      (hZ' : (boundary Z').pts = ⋃ j, Boundary.movePt (P' t j) '' (A' j).pts) :
      (boundary (Z.tensor Z')).pts = ⋃ j : κ ⊕ κ', Boundary.movePt
        (Sum.elim (fun j => Block.lHalf.comp (P t j)) (fun j => Block.rHalf.comp (P' t j)) j) ''
          (Sum.elim A A' j).pts := by
    show Boundary.movePt Block.lHalf '' _ ∪ Boundary.movePt Block.rHalf '' _ = _
    rw [hZ, hZ', iUnion_sum, image_iUnion, image_iUnion]
    simp only [Sum.elim_inl, Sum.elim_inr, Boundary.image_movePt_comp]
  refine ⟨κ ⊕ κ', inferInstance, _, Sum.elim A A', isPath_sum hP hP', hpts X X' 0 hX hX',
    hpts Y Y' 1 hY hY', ?_⟩
  show T.figure.map _ ⊔ T'.figure.map _ = _
  rw [hT, hT', iSup_sum, Figure.map_iSup, Figure.map_iSup]
  refine congrArg₂ (· ⊔ ·) (iSup_congr fun j => ?_) (iSup_congr fun j => ?_)
  · exact Boundary.tubeFigure_map_tube _ contDiff_const (contDiff_pi.1 hP.contDiff j)
  · exact Boundary.tubeFigure_map_tube _ contDiff_const (contDiff_pi.1 hP'.contDiff j)

/-- **Rest after a motion.** -/
theorem IsMotion.comp_id {T : RibbonDiagramB C X Y} (h : IsMotion T) :
    IsMotion (T.comp (RibbonDiagramB.id Y)) := by
  obtain ⟨κ, _, P, A, hP, hX, hY, hT⟩ := h
  have hQ : Block.IsPath fun _ : ℝ => P 1 := Block.isPath_const (hP.isConfig 1)
  obtain ⟨T₁, h₁⟩ := exists_diagram_tubeFigure A hP _ _ hX hY
  obtain ⟨T₂, h₂⟩ := exists_diagram_tubeFigure A hQ _ _ hY hY
  obtain ⟨T₃, h₃⟩ := T₁.exists_isStack T₂
  have hcyl (j) : ((A j).cylinderDiagram).figure = (A j).cylinder :=
    (A j).isVertical_cylinderDiagram
  have key := h₃.figure_tubes (D := fun j => (A j).cylinderDiagram)
    (D' := fun j => (A j).cylinderDiagram) (S := fun j => (A j).cylinderDiagram) (fun j =>
      Diagram.isStack_iff.2 (by rw [hcyl]; exact (cylinder_sup (A j)).symm)) hP hQ rfl
      (by simp only [hcyl]; exact h₁) (by simp only [hcyl]; exact h₂)
  refine ⟨κ, ‹_›, _, A, hP.concat hQ rfl, ?_, ?_, ?_⟩
  · rw [Block.concat_zero P hQ]
    exact hX
  · rw [Block.concat_one hP rfl]
    exact hY
  · have e := Diagram.isStack_iff.1 h₃
    rw [h₁, h₂, ← hT, ← Boundary.cylinder_eq_iSup A (P 1) hY] at e
    simp only [hcyl] at key
    exact e.symm.trans key

end RefinedNotions.PunctureMotions

end
