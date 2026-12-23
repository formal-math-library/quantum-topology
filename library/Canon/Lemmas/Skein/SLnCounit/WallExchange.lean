/-
Exchanging what a drawing has in the column for a layer on top of it.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.Skein.SLnCounit.Column
import Canon.Lemmas.Skein.SLnCounit.InsertionLayer

/-!
# Exchanging the contents of the column for a layer

Two diagrams with the tops `Al ⊗ (Y ⊗ Br)` and `Al ⊗ (X ⊗ Br)` which are retracted to the lower
half of the cube agree outside the column.  In it, the first, continued by vertical strands over
the middle of its top, is a diagram `E₀`, and the second is a diagram `W`.  When the value of `E₀`
is that of `W` followed by a diagram `P'`, the value of the first is that of the second followed
by a morphism which acts on the middle of the row as a diagram `P` drawn as `P'` is in the column.

## Main definitions

* `Skein.SLnCounit.middleTop`: the middle of a row of three, in the upper half of the cube.

## Main results

* `Skein.SLnCounit.exists_insertion_of_column`: the exchange.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The middle of a row of three, in the upper half of the cube. -/
def middleTop (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 1 / 2 + p.2.1 / 4, (1 + p.2.2) / 2)

/-- It is the left half of the right half, retracted to the upper half. -/
theorem middleTop_eq : middleTop =
    squeeze true ∘ Block.tube (fun _ => Block.rHalf) ∘ Block.tube (fun _ => Block.lHalf) := by
  funext p
  simp only [middleTop, Function.comp_apply, Block.tube, Block.app, Block.lHalf, Block.rHalf,
    Block.rect, squeeze, level]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try ring)

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ} {r ρ : ℝ} {Z : ℝ → ℝ}
  {A Al Br X Y : Boundary (VectorCat R n v)}

/-- The cylinder over two boundaries side by side. -/
theorem cylinder_tensor : (X.tensor Y).cylinder =
    X.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
      Y.cylinder.map (Block.tube fun _ => Block.rHalf) := by
  rw [Boundary.cylinder_eq_iSup ![X, Y] ![Block.lHalf, Block.rHalf]
    (Boundary.tensor_pts_eq_iUnion X Y), iSup_fin_two]
  rfl

/-- A diagram drawn by the column lies in the column. -/
theorem mem_column_of_mem_map (E : Diagram X Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v}
    (hz : z ∈ (E.figure.map (column r ρ Z)).1) : z.1 ∈ column r ρ Z '' Icc 0 1 := by
  obtain ⟨y, hy, rfl⟩ := hz
  have h := E.mem_openSquare_and_mem_Icc_of_mem_support (E.fst_mem_support_of_mem_figure hy)
  have h1 : (y.1.1, y.1.2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := h.1
  exact ⟨y.1, ⟨⟨h1.1.1.le, h1.2.1.le, h.2.1⟩, h1.1.2.le, h1.2.2.le, h.2.2⟩, rfl⟩

/-- The squares of a diagram drawn by the column meet the column. -/
theorem range_inter_column_of_mem_map (E : Diagram X Y)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (VectorCat R n v)}
    (hw : w ∈ (E.figure.map (column r ρ Z)).2) :
    (range w.1 ∩ column r ρ Z '' Icc 0 1).Nonempty := by
  obtain ⟨y, hy, rfl⟩ := hw
  have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have h := E.mem_openSquare_and_mem_Icc_of_mem_support
    (E.apply_mem_support_of_mem_figure hy ⟨(0, 0), hq⟩)
  have h1 : ((y.1 ⟨(0, 0), hq⟩).1, (y.1 ⟨(0, 0), hq⟩).2.1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    h.1
  exact ⟨_, ⟨⟨(0, 0), hq⟩, rfl⟩, y.1 ⟨(0, 0), hq⟩,
    ⟨⟨h1.1.1.le, h1.2.1.le, h.2.1⟩, h1.1.2.le, h1.2.2.le, h.2.2⟩, rfl⟩

/-- **In the upper half the column is the middle block** in the second coordinate. -/
theorem mem_Icc_of_mem_column (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) {p : ℝ × ℝ × ℝ} (hp : p ∈ column r ρ Z '' Icc 0 1)
    (hz : 1 / 2 ≤ p.2.2) : p.2.1 ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  obtain ⟨-, -, h⟩ := (mem_column_image_iff hr hr' hρ hZ).1 hp
  have hs : columnShare p.2.2 = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  simp only [columnMid, columnDepth, hs] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  constructor <;> linarith

/-- The two sides of a row of three, in the upper half of the cube. -/
def sidesTop (Al Br : Boundary (VectorCat R n v)) : Figure (VectorCat R n v) :=
  (Al.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
    (Br.cylinder.map (Block.tube fun _ => Block.rHalf)).map
      (Block.tube fun _ => Block.rHalf)).map (squeeze true)

/-- A row of three in the upper half: the sides and the middle. -/
theorem map_squeeze_row (F : Figure (VectorCat R n v)) :
    (Al.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
      (F.map (Block.tube fun _ => Block.lHalf) ⊔
        Br.cylinder.map (Block.tube fun _ => Block.rHalf)).map
        (Block.tube fun _ => Block.rHalf)).map (squeeze true) =
      sidesTop Al Br ⊔ F.map middleTop := by
  have hL : Differentiable ℝ (Block.tube fun _ => Block.lHalf) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have hR : Differentiable ℝ (Block.tube fun _ => Block.rHalf) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have hS : Differentiable ℝ (squeeze true) := (contDiff_squeeze true).differentiable (by simp)
  rw [sidesTop, middleTop_eq, ← Figure.map_map (hR.comp hL) hS, ← Figure.map_map hL hR,
    Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup]
  ac_rfl

/-- The sides lie outside the column. -/
theorem notMem_column_of_mem_sidesTop (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × VectorCat R n v}
    (hz : z ∈ (sidesTop Al Br).1) : z.1 ∉ column r ρ Z '' Icc 0 1 := by
  intro hK
  obtain ⟨y, hy, rfl⟩ := hz
  rcases hy with ⟨y, hy, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · obtain ⟨a, ha, t, ht, x, hx, b, hb, w, rfl⟩ := hy
    obtain ⟨-, h0, h1⟩ := Al.mem_openSquare a ha
    have h := mem_Icc_of_mem_column hr hr' hρ hZ hK (by
      simp [Block.tube, squeeze, level]; linarith [ht.1])
    simp [Block.tube, Block.app, Block.lHalf, Block.rect, squeeze] at h
    linarith [h.1]
  · obtain ⟨a, ha, t, ht, x, hx, b, hb, w, rfl⟩ := hy
    obtain ⟨-, h0, h1⟩ := Br.mem_openSquare a ha
    have h := mem_Icc_of_mem_column hr hr' hρ hZ hK (by
      simp [Block.tube, squeeze, level]; linarith [ht.1])
    simp [Block.tube, Block.app, Block.rHalf, Block.rect, squeeze] at h
    linarith [h.2]

/-- The sides have no coupons. -/
theorem sidesTop_snd : (sidesTop Al Br).2 = ∅ := by
  simp [sidesTop, Figure.map, Boundary.cylinder]

/-- **The exchange**: what a diagram has in the column becomes a layer on top. -/
theorem exists_insertion_of_column (hr : 0 < r) (hr' : r ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r Z) (hA : A.IsCentred) (hAl : Al.IsCentred) (hBr : Br.IsCentred)
    (hX : X.IsCentred) (hY : Y.IsCentred) (P P' : Diagram X Y) (W : Diagram X X)
    (E₀ : Diagram X Y) (T₀ : Diagram A (Al.tensor (Y.tensor Br)))
    (T : Diagram A (Al.tensor (X.tensor Br)))
    (hval : E₀.presentedVal (VectorCat.isRibbon_twist v) hX hY =
      W.presentedVal (VectorCat.isRibbon_twist v) hX hX ≫
        P'.presentedVal (VectorCat.isRibbon_twist v) hX hY)
    (hP : P.figure.map middleTop = (P'.figure.map (squeeze true)).map (column r ρ Z))
    (hin₀ : {z | z ∈ (T₀.figure.map (squeeze false)).1 ∧ z.1 ∈ column r ρ Z '' Icc 0 1} ∪
      (Y.cylinder.map middleTop).1 = (E₀.figure.map (column r ρ Z)).1)
    (hin₀' : {w | w ∈ (T₀.figure.map (squeeze false)).2 ∧
        (range w.1 ∩ column r ρ Z '' Icc 0 1).Nonempty} = (E₀.figure.map (column r ρ Z)).2)
    (hin : {z | z ∈ (T.figure.map (squeeze false)).1 ∧ z.1 ∈ column r ρ Z '' Icc 0 1} =
      ((W.figure.map (squeeze false)).map (column r ρ Z)).1)
    (hin' : {w | w ∈ (T.figure.map (squeeze false)).2 ∧
        (range w.1 ∩ column r ρ Z '' Icc 0 1).Nonempty} =
      ((W.figure.map (squeeze false)).map (column r ρ Z)).2)
    (hout : ∀ z, z.1 ∉ column r ρ Z '' Icc 0 1 →
      (z ∈ (T₀.figure.map (squeeze false)).1 ↔ z ∈ (T.figure.map (squeeze false)).1))
    (hout' : ∀ w : (unitSquare → ℝ × ℝ × ℝ) × Arrow (VectorCat R n v),
      Disjoint (range w.1) (column r ρ Z '' Icc 0 1) →
      (w ∈ (T₀.figure.map (squeeze false)).2 ↔ w ∈ (T.figure.map (squeeze false)).2)) :
    ∃ M, IsInsertion M (P.presentedVal (VectorCat.isRibbon_twist v) hX hY)
        (strandCount Al.evalObj.word) (strandCount Br.evalObj.word) ∧
      T₀.presentedVal (VectorCat.isRibbon_twist v) hA (hAl.tensor (hY.tensor hBr)) =
        T.presentedVal (VectorCat.isRibbon_twist v) hA (hAl.tensor (hX.tensor hBr)) ≫ M := by
  obtain ⟨L, hL, hM⟩ := exists_insertionLayer hAl hBr hX hY P
  obtain ⟨H₀, hH₀⟩ := T₀.exists_isStack (Al.tensor (Y.tensor Br)).cylinderDiagram
  obtain ⟨H, hH⟩ := T.exists_isStack L
  obtain ⟨S, hS⟩ := W.exists_isStack P'
  refine ⟨_, hM, ?_⟩
  have hid := (isCentredEvaluation_presentedVal (VectorCat.isRibbon_twist v)).vertical
    (hAl.tensor (hY.tensor hBr)) (Al.tensor (Y.tensor Br)).isVertical_cylinderDiagram
  have e₀ := hH₀.presentedVal_eq (hθ := VectorCat.isRibbon_twist v) hA
    (hAl.tensor (hY.tensor hBr)) (hAl.tensor (hY.tensor hBr))
  rw [hid, Category.comp_id] at e₀
  rw [← e₀, ← hH.presentedVal_eq (hθ := VectorCat.isRibbon_twist v) hA
    (hAl.tensor (hX.tensor hBr)) (hAl.tensor (hY.tensor hBr))]
  have e1 : ((Al.tensor (Y.tensor Br)).cylinderDiagram).figure.map (squeeze true) =
      sidesTop Al Br ⊔ Y.cylinder.map middleTop := by
    rw [Boundary.figure_cylinderDiagram, cylinder_tensor, cylinder_tensor, map_squeeze_row]
  have e2 : L.figure.map (squeeze true) = sidesTop Al Br ⊔ P.figure.map middleTop := by
    rw [hL, map_squeeze_row]
  rw [Diagram.IsStack, e1] at hH₀
  rw [Diagram.IsStack, e2, hP] at hH
  obtain ⟨hS1, hS2⟩ := Figure.map_union (f := column r ρ Z) hS.1 hS.2
  have hside : ∀ z ∈ (sidesTop Al Br).1, z.1 ∉ column r ρ Z '' Icc 0 1 := fun z hz =>
    notMem_column_of_mem_sidesTop hr hr' hρ hZ hz
  have hYin : ∀ z ∈ (Y.cylinder.map middleTop).1, z.1 ∈ column r ρ Z '' Icc 0 1 := fun z hz =>
    mem_column_of_mem_map E₀ (hin₀ ▸ Or.inr hz)
  have hPin : ∀ z ∈ ((P'.figure.map (squeeze true)).map (column r ρ Z)).1,
      z.1 ∈ column r ρ Z '' Icc 0 1 := fun z hz =>
    mem_column_of_mem_map S (hS1 ▸ Or.inr hz)
  have hPin' : ∀ w ∈ ((P'.figure.map (squeeze true)).map (column r ρ Z)).2,
      (range w.1 ∩ column r ρ Z '' Icc 0 1).Nonempty := fun w hw =>
    range_inter_column_of_mem_map S (hS2 ▸ Or.inr hw)
  have hY2 : (Y.cylinder.map middleTop).2 = ∅ := by simp [Figure.map, Boundary.cylinder]
  refine presentedVal_eq_of_column (VectorCat.isRibbon_twist v) hr hr' hρ hZ hA
    (hAl.tensor (hY.tensor hBr)) hX hY ![H₀, H] ![E₀, S] (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    (fun i j z hz hzK => ?_) (fun i j w hw hwK => ?_) ?_
  · refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero]
    · rw [← hin₀, hH₀.1]
      ext z
      constructor
      · rintro ⟨h | h | h, hK⟩
        · exact Or.inl ⟨h, hK⟩
        · exact absurd hK (hside z h)
        · exact Or.inr h
      · rintro (⟨h, hK⟩ | h)
        · exact ⟨Or.inl h, hK⟩
        · exact ⟨Or.inr (Or.inr h), hYin z h⟩
    · rw [← hin₀', hH₀.2]
      ext w
      simp [sidesTop_snd, hY2]
  · refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [hS1, ← hin, hH.1]
      ext z
      constructor
      · rintro ⟨h | h | h, hK⟩
        · exact Or.inl ⟨h, hK⟩
        · exact absurd hK (hside z h)
        · exact Or.inr h
      · rintro (⟨h, hK⟩ | h)
        · exact ⟨Or.inl h, hK⟩
        · exact ⟨Or.inr (Or.inr h), hPin z h⟩
    · rw [hS2, ← hin', hH.2]
      ext w
      constructor
      · rintro ⟨h | h | h, hK⟩
        · exact Or.inl ⟨h, hK⟩
        · simp [sidesTop_snd] at h
        · exact Or.inr h
      · rintro (⟨h, hK⟩ | h)
        · exact ⟨Or.inl h, hK⟩
        · exact ⟨Or.inr (Or.inr h), hPin' w h⟩
  · revert i j
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hH₀.1, hH.1]
    refine ⟨⟨fun h => h, ?_⟩, ?_, fun h => h⟩
    · rintro (h | h | h)
      · exact Or.inl ((hout z hzK).1 h)
      · exact Or.inr (Or.inl h)
      · exact absurd (hYin z h) hzK
    · rintro (h | h | h)
      · exact Or.inl ((hout z hzK).2 h)
      · exact Or.inr (Or.inl h)
      · exact absurd (hPin z h) hzK
  · revert i j
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hH₀.2, hH.2]
    refine ⟨⟨fun h => h, ?_⟩, ?_, fun h => h⟩
    · rintro (h | h | h)
      · exact Or.inl ((hout' w hwK).1 h)
      · exact Or.inr (Or.inl h)
      · exact absurd h (hY2 ▸ notMem_empty w)
    · rintro (h | h | h)
      · exact Or.inl ((hout' w hwK).2 h)
      · exact Or.inr (Or.inl h)
      · obtain ⟨p, hp, hpK⟩ := hPin' w h
        exact absurd hpK (disjoint_left.1 hwK hp)
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hval, hS.presentedVal_eq (hθ := VectorCat.isRibbon_twist v) hX hX hY]

end Skein.SLnCounit

end
