import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Lemmas.RibbonTangleFunctor.MovingPoints

/-!
# Drawings of rebracketings

Two rows of letters that differ by a rebracketing are joined by parallel strands. Points that move
from the places of the one row to the places of the other one, and keep their order all the way,
draw the rebracketing, up to deformation.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isDeformableTo_struct`: diagrams that draw parallel strands.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

variable {C : Type u}

/-- The centre of a rectangle lies below the centre of a rectangle above it. -/
theorem app_snd_lt {m m' : Block} (hm : Block.IsRect m) (hm' : Block.IsRect m')
    (h : Block.YBelow m m') : (m.app (1 / 2, 1 / 2)).2 < (m'.app (1 / 2, 1 / 2)).2 := by
  have h1 := hm.2.2.2.1
  have h2 := hm'.2.2.2.1
  rw [Block.app_snd, Block.app_snd, hm.1, hm'.1]
  unfold Block.YBelow at h
  linarith

/-- The places of a row do not change the first coordinate. -/
theorem app_fst_of_mem_places (X : FreeMonoidalCategory (C × Bool)) :
    ∀ m ∈ places X, ∀ p, (m.app p).1 = p.1 ∧ m.lin (1, 0) = (1, 0) := by
  have hl : ∀ p : ℝ × ℝ, (Block.lHalf.app p).1 = p.1 := fun p => by
    simp [Block.lHalf, Block.app_rect]
  have hr : ∀ p : ℝ × ℝ, (Block.rHalf.app p).1 = p.1 := fun p => by
    simp [Block.rHalf, Block.app_rect]
  induction X with
  | of a =>
    intro m hm p
    rw [places, List.mem_singleton] at hm
    rw [hm, Block.app_one, Block.lin_one]
    exact ⟨rfl, rfl⟩
  | unit =>
    intro m hm
    simp [places] at hm
  | tensor X Y ihX ihY =>
    intro m hm p
    rw [places, List.mem_append, List.mem_map, List.mem_map] at hm
    rcases hm with ⟨m', hm', rfl⟩ | ⟨m', hm', rfl⟩
    · rw [Block.app_comp, Block.lin_comp, hl, (ihX m' hm' p).2]
      exact ⟨(ihX m' hm' p).1, by simp [Block.lHalf, Block.lin_rect]⟩
    · rw [Block.app_comp, Block.lin_comp, hr, (ihY m' hm' p).2]
      exact ⟨(ihY m' hm' p).1, by simp [Block.rHalf, Block.lin_rect]⟩

/-- The framed points of a row: one for each letter, at the centre of its place. -/
theorem boundary_pts_fin (X : FreeMonoidalCategory (C × Bool)) {n : ℕ} (hX : (ends X).length = n)
    (hp : (places X).length = n) : (boundary X).pts = range fun j : Fin n =>
      (((places X)[j.1]'(hp ▸ j.2)).app (1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ),
        (ends X)[j.1]'(hX ▸ j.2)) := by
  rw [boundary_pts_eq X]
  refine (iSup_mem_list_eq_iSup_fin ((places X).zip (ends X))
    (by rw [List.length_zip, hp, hX, min_self])
    (fun z => Boundary.movePt z.1 '' (point z.2).pts)).trans ?_
  rw [← iUnion_singleton_eq_range]
  refine iSup_congr fun j => ?_
  simp only [List.getElem_zip, point, image_singleton, Boundary.movePt,
    (app_fst_of_mem_places X _ (List.getElem_mem _) 0).2]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Parallel strands.** Points move in the square from the places of a row to the places of the
same row with other brackets. They keep their order in the second coordinate, and their framing
vectors point to the front. Then a diagram with their figure can be deformed into the drawing of the
rebracketing. -/
theorem isDeformableTo_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) {n : ℕ}
    (hX : (ends X).length = n) (hpX : (places X).length = n) (hpY : (places Y).length = n)
    {W : MovingPoints (Fin n) C}
    (hletter : ∀ j : Fin n, (W.colour j, W.dir j) = (ends X)[j.1]'(hX ▸ j.2))
    (h0 : ∀ j : Fin n, W.pos j 0 = ((places X)[j.1]'(hpX ▸ j.2)).app (1 / 2, 1 / 2) ∧
      W.frame j 0 = (1, 0))
    (h1 : ∀ j : Fin n, W.pos j 1 = ((places Y)[j.1]'(hpY ▸ j.2)).app (1 / 2, 1 / 2) ∧
      W.frame j 1 = (1, 0))
    (hframe : ∀ i t, 0 < (W.frame i t).1) (hlt : ∀ i j, i < j → ∀ t, (W.pos i t).2 < (W.pos j t).2)
    {D D' : Diagram (boundary X) (boundary Y)} (hD : D.figure = W.figure)
    (hD' : D'.figure = (RibbonDiagramB.struct s).figure) : D.IsDeformableTo D' := by
  have he := ends_eq_of_hom s
  let c : Fin n → Block := fun j => (places X)[j.1]'(hpX ▸ j.2)
  let c' : Fin n → Block := fun j => (places Y)[j.1]'(hpY ▸ j.2)
  let x : Fin n → C × Bool := fun j => (ends X)[j.1]'(hX ▸ j.2)
  have hr : ∀ j, Block.IsRect (c j) := fun j => isRect_of_mem_places X _ (List.getElem_mem _)
  have hr' : ∀ j, Block.IsRect (c' j) := fun j => isRect_of_mem_places Y _ (List.getElem_mem _)
  have hy : ∀ i j : Fin n, i < j → Block.YBelow (c i) (c j) := fun i j hij =>
    List.pairwise_iff_getElem.1 (pairwise_places X) i.1 j.1 _ _ hij
  have hy' : ∀ i j : Fin n, i < j → Block.YBelow (c' i) (c' j) := fun i j hij =>
    List.pairwise_iff_getElem.1 (pairwise_places Y) i.1 j.1 _ _ hij
  have hP : Block.IsPath (fun t j => Block.slide (c j) (c' j) t) :=
    Block.isPath_slide fun u hu => Block.isConfig_segment hr hr' (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨0, hy i j h, hy' i j h⟩
      · exact ⟨1, hy j i h, hy' j i h⟩) hu
  have hfig : (letterPoints x hP).figure = (RibbonDiagramB.struct s).figure := by
    refine (figure_letterPoints x hP).trans (Eq.symm ((iSup_mem_list_eq_iSup_fin
      (((places X).zip (places Y)).zip (ends X))
      (by rw [List.length_zip, List.length_zip, hpX, hpY, hX, min_self, min_self])
      (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2))).trans ?_))
    simp only [List.getElem_zip]
    rfl
  have hS : ∀ t, smoothStep (1 / 3) (2 / 3) t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hlt' : ∀ i j, i < j → ∀ t,
      ((letterPoints x hP).pos i t).2 < ((letterPoints x hP).pos j t).2 := fun i j hij t =>
    app_snd_lt ((hr i).combo (hr' i) (hS t)) ((hr j).combo (hr' j) (hS t))
      ((hy i j hij).combo (hy' i j hij) (hS t))
  have hfr : ∀ j t, (letterPoints x hP).frame j t = (1, 0) := by
    intro j t
    show (Block.slide (c j) (c' j) t).lin (1, 0) = _
    have e := (app_fst_of_mem_places X (c j) (List.getElem_mem _) 0).2
    have e' := (app_fst_of_mem_places Y (c' j) (List.getElem_mem _) 0).2
    simp only [Block.lin, one_smul, zero_smul, add_zero] at e e' ⊢
    simp only [Block.slide, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, e, e']
    rw [← add_smul, sub_add_cancel, one_smul]
  have hlt2 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i < j → ∀ t,
      ((1 - u) • W.pos i t + u • (letterPoints x hP).pos i t).2 <
        ((1 - u) • W.pos j t + u • (letterPoints x hP).pos j t).2 := by
    intro u hu i j hij t
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      linarith [hlt i j hij t]
    · nlinarith [mul_pos h (sub_pos.2 (hlt' i j hij t)),
        mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 (hlt i j hij t)).le]
  have hX0 : (boundary X).pts = (W.boundary 0).pts := by
    rw [boundary_pts_fin X hX hpX]
    refine congrArg range (funext fun j => ?_)
    rw [(h0 j).1, (h0 j).2, ← hletter j]
  have hY1 : (boundary Y).pts = (W.boundary 1).pts := by
    rw [boundary_pts_fin Y (he ▸ hX) hpY]
    refine congrArg range (funext fun j => ?_)
    simp only [(h1 j).1, (h1 j).2, ← he, ← hletter j]
  refine isDeformableTo_of_segment W (letterPoints x hP) ?_ ?_ (fun j => ?_) (fun j => ?_) ?_ ?_ hX0
    hY1 hD (hD'.trans hfig.symm)
  · exact funext fun j => (congrArg Prod.fst (hletter j)).symm
  · exact funext fun j => (congrArg Prod.snd (hletter j)).symm
  · rw [hfr, (h0 j).1, (h0 j).2]
    refine ⟨?_, rfl⟩
    show (Block.slide (c j) (c' j) 0).app _ = _
    rw [Block.slide_of_le (by norm_num)]
    rfl
  · rw [hfr, (h1 j).1, (h1 j).2]
    refine ⟨?_, rfl⟩
    show (Block.slide (c j) (c' j) 1).app _ = _
    rw [Block.slide_of_ge (by norm_num)]
    rfl
  · intro u hu i j t h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd (congrArg Prod.snd h) (hlt2 u hu i j hij t).ne
    · exact hij
    · exact absurd (congrArg Prod.snd h) (hlt2 u hu j i hij t).ne'
  · intro u hu i t h
    have h' := congrArg Prod.fst h
    rw [hfr] at h'
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_one] at h'
    rcases hu.1.eq_or_lt with h6 | h6
    · rw [← h6] at h'
      linarith [hframe i t]
    · linarith [mul_nonneg (sub_nonneg.2 hu.2) (hframe i t).le]

end ComparisonTheorems.RibbonTangleFunctor

end
