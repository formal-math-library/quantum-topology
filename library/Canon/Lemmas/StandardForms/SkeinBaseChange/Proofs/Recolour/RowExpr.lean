/-
Rows of little coupons, one on each entry of a row, and two coupons on one straight ribbon.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.LaneExpr
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.TubeSystem

/-!
# Rows of little coupons

A list of morphisms between signed colours gives an expression between the two rows bracketed to
the right: a juxtaposition of coupons with one leg on each side. It is drawn by the vertical lines
of the first row in the lower third of the cube, those of the second in the upper third and one
square on each place, and its value is the tensor product of the morphisms.

## Main definitions

* `StandardForms.SkeinBaseChange.ColourChange`: a morphism between two signed colours.
* `StandardForms.SkeinBaseChange.changeRow`: the expression of a list of them.
* `StandardForms.SkeinBaseChange.changePair`: two coupons on one straight ribbon.

## Main results

* `StandardForms.SkeinBaseChange.mem_figure_changeRow_iff`, `figure_changeRow_snd`,
  `eval_changeRow`: the drawing and the value of a row.
* `StandardForms.SkeinBaseChange.mem_figure_changePair_iff`, `figure_changePair_snd`: the drawing
  of two coupons on one ribbon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u}

/-- A coloured point of space moved by the map of space of one block. -/
def moveByBlock (m : Block) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (Block.tube (fun _ => m) z.1, m.linTube z.2.1, m.linTube z.2.2.1, z.2.2.2)

/-- The lines over points moved by a rectangular block are the moved lines. -/
theorem mem_column_iff_of_pts {A B : Boundary C} {b h : ℝ}
    (hB : B.pts = Boundary.movePt (Block.rect 0 1 b h) '' A.pts)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ B.column ↔ z ∈ moveByBlock (Block.rect 0 1 b h) '' A.column := by
  obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := z
  constructor
  · rintro ⟨_, ha', x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩
    rw [hB] at ha'
    obtain ⟨a, ha, rfl⟩ := ha'
    simp only [Boundary.movePt, Block.app_rect, Block.lin_rect] at e1 e2 e3 e4 e5 e6 e7 e8
    subst e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨((a.1.1, a.1.2, p3), (0, 0, x * outward a.2.2.2), (y * a.2.1.1, y * a.2.1.2, n3),
      a.2.2.1), ⟨a, ha, x, hx, y, hy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp only [moveByBlock, Block.tube, Block.app_rect, Block.linTube_apply, Block.lin_rect,
      Prod.mk.injEq]
    refine ⟨trivial, ⟨?_, ?_, trivial⟩, ⟨?_, ?_, trivial⟩, trivial⟩ <;> ring
  · rintro ⟨w, ⟨a, ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩, he⟩
    simp only [moveByBlock, Block.tube, Block.app_rect, Block.linTube_apply, Block.lin_rect,
      Prod.mk.injEq] at he
    obtain ⟨⟨f1, f2, -⟩, ⟨f3, f4, f5⟩, ⟨f6, f7, -⟩, f8⟩ := he
    refine ⟨Boundary.movePt (Block.rect 0 1 b h) a, hB ▸ mem_image_of_mem _ ha, x, hx, y, hy, ?_⟩
    simp only [Boundary.movePt, Block.app_rect, Block.lin_rect]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← f1, e1]
    · rw [← f2, e2]
    · rw [← f3, e3]; ring
    · rw [← f4, e4]; ring
    · rw [← f5, e5]
    · rw [← f6, e6]; ring
    · rw [← f7, e7]; ring
    · rw [← f8, e8]

/-- The lines over a juxtaposition are the lines over the two parts, moved into the halves. -/
theorem column_tensor (A B : Boundary C) :
    (A.tensor B).column =
      moveByBlock Block.lHalf '' A.column ∪ moveByBlock Block.rHalf '' B.column := by
  let A' : Boundary C :=
    { pts := Boundary.movePt Block.lHalf '' A.pts
      finite := A.finite.image _
      mem_openSquare := fun a ha => (A.tensor B).mem_openSquare a (Or.inl ha)
      framing_ne_zero := fun a ha => (A.tensor B).framing_ne_zero a (Or.inl ha)
      position_injective := fun a ha b hb =>
        (A.tensor B).position_injective a (Or.inl ha) b (Or.inl hb) }
  let B' : Boundary C :=
    { pts := Boundary.movePt Block.rHalf '' B.pts
      finite := B.finite.image _
      mem_openSquare := fun a ha => (A.tensor B).mem_openSquare a (Or.inr ha)
      framing_ne_zero := fun a ha => (A.tensor B).framing_ne_zero a (Or.inr ha)
      position_injective := fun a ha b hb =>
        (A.tensor B).position_injective a (Or.inr ha) b (Or.inr hb) }
  have hA : ∀ z, z ∈ A'.column ↔ z ∈ moveByBlock Block.lHalf '' A.column :=
    mem_column_iff_of_pts (A := A) (B := A') rfl
  have hB : ∀ z, z ∈ B'.column ↔ z ∈ moveByBlock Block.rHalf '' B.column :=
    mem_column_iff_of_pts (A := B) (B := B') rfl
  ext z
  rw [mem_union, ← hA z, ← hB z]
  constructor
  · rintro ⟨a, ha | ha, h⟩
    exacts [Or.inl ⟨a, ha, h⟩, Or.inr ⟨a, ha, h⟩]
  · rintro (⟨a, ha, h⟩ | ⟨a, ha, h⟩)
    exacts [⟨a, Or.inl ha, h⟩, ⟨a, Or.inr ha, h⟩]

/-- A figure retracted by the map of space of one block has the moved coloured points. -/
theorem fst_map_tube_const [Category.{v} C] (T : Figure C) (m : Block) :
    (T.map (Block.tube fun _ => m)).1 = moveByBlock m '' T.1 := by
  simp only [Figure.map, Block.fderiv_tube_const]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A morphism between the objects of two signed colours. -/
structure ColourChange (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The signed colour of the source. -/
  src : C × Bool
  /-- The signed colour of the target. -/
  tgt : C × Bool
  /-- The morphism. -/
  map : signedObj src ⟶ signedObj tgt

/-- The row of the sources of a list of changes. -/
abbrev srcRow (l : List (ColourChange C)) : FreeMonoidalCategory (C × Bool) :=
  listRow (l.map ColourChange.src)

/-- The row of the targets of a list of changes. -/
abbrev tgtRow (l : List (ColourChange C)) : FreeMonoidalCategory (C × Bool) :=
  listRow (l.map ColourChange.tgt)

/-- The juxtaposition of the coupons of a list of changes. -/
def changeRow : (l : List (ColourChange C)) → RibbonDiagramB C (srcRow l) (tgtRow l)
  | [] => RibbonDiagramB.id FreeMonoidalCategory.unit
  | [e] => RibbonDiagramB.coupon (.of e.src) (.of e.tgt) e.map
  | e :: e' :: l =>
    (RibbonDiagramB.coupon (.of e.src) (.of e.tgt) e.map).tensor (changeRow (e' :: l))

/-- The tensor product of the morphisms of a list of changes. -/
def changeMorphism : (l : List (ColourChange C)) →
    (RibbonDiagramB.obj (srcRow l) ⟶ RibbonDiagramB.obj (tgtRow l))
  | [] => 𝟙 _
  | [e] => e.map
  | e :: e' :: l => e.map ⊗ₘ changeMorphism (e' :: l)

/-- The value of a row of coupons is the tensor product of their morphisms. -/
theorem eval_changeRow [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    ∀ l : List (ColourChange C), eval θ (changeRow l) = changeMorphism l
  | [] => rfl
  | [_] => rfl
  | e :: e' :: l => by
    change e.map ⊗ₘ eval θ (changeRow (e' :: l)) = _
    rw [eval_changeRow θ (e' :: l)]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure of two single legs: the lines of the two colours in the outer thirds. -/
theorem mem_legs_pair_iff {a b : C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    (z ∈ (⨆ w ∈ (places (FreeMonoidalCategory.of a)).zip (ends (FreeMonoidalCategory.of a)),
        legFigure false w.1 w.2).1 ∨
      z ∈ (⨆ w ∈ (places (FreeMonoidalCategory.of b)).zip (ends (FreeMonoidalCategory.of b)),
        legFigure true w.1 w.2).1) ↔
      (z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧ z.1.2.2 ∈ Icc (0 : ℝ) (1 / 3)) ∨
        (z ∈ (boundary (FreeMonoidalCategory.of b)).column ∧ z.1.2.2 ∈ Icc (2 / 3 : ℝ) 1) := by
  simp only [mem_legs_single_iff, Bool.false_eq_true, if_false, if_true]
  norm_num

/-- The coloured points of a row of coupons: the lines of the sources in the lower third and of
the targets in the upper third. -/
theorem mem_figure_changeRow_iff : ∀ (l : List (ColourChange C))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C), z ∈ (changeRow l).figure.1 ↔
      (z ∈ (boundary (srcRow l)).column ∧ z.1.2.2 ∈ Icc (0 : ℝ) (1 / 3)) ∨
        (z ∈ (boundary (tgtRow l)).column ∧ z.1.2.2 ∈ Icc (2 / 3 : ℝ) 1)
  | [], z => by
    simp only [changeRow, RibbonDiagramB.figure, Boundary.mem_cylinder_iff, srcRow, tgtRow,
      List.map_nil, listRow]
    constructor
    · rintro ⟨-, a, ha, -⟩
      exact ha.elim
    · rintro (⟨⟨a, ha, -⟩, -⟩ | ⟨⟨a, ha, -⟩, -⟩) <;> exact ha.elim
  | [e], z => by
    simp only [changeRow, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
      mem_empty_iff_false, or_false]
    exact mem_legs_pair_iff
  | e :: e' :: l, z => by
    have ih := mem_figure_changeRow_iff (e' :: l)
    change z ∈ ((RibbonDiagramB.coupon (.of e.src) (.of e.tgt) e.map).figure.map
        (Block.tube fun _ => Block.lHalf)).1 ∪
      ((changeRow (e' :: l)).figure.map (Block.tube fun _ => Block.rHalf)).1 ↔ _
    simp only [fst_map_tube_const, srcRow, tgtRow, List.map_cons, listRow,
      RibbonDiagramB.boundary, column_tensor, mem_union, mem_image]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
          mem_empty_iff_false, or_false, mem_legs_pair_iff] at hw
        rcases hw with ⟨hw, ht⟩ | ⟨hw, ht⟩
        exacts [Or.inl ⟨Or.inl ⟨w, hw, rfl⟩, ht⟩, Or.inr ⟨Or.inl ⟨w, hw, rfl⟩, ht⟩]
      · rcases (ih w).1 hw with ⟨hw, ht⟩ | ⟨hw, ht⟩
        exacts [Or.inl ⟨Or.inr ⟨w, hw, rfl⟩, ht⟩, Or.inr ⟨Or.inr ⟨w, hw, rfl⟩, ht⟩]
    · rintro (⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, ht⟩ | ⟨⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, ht⟩)
      · refine Or.inl ⟨w, ?_, rfl⟩
        simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
          mem_empty_iff_false, or_false, mem_legs_pair_iff]
        exact Or.inl ⟨hw, ht⟩
      · exact Or.inr ⟨w, (ih w).2 (Or.inl ⟨hw, ht⟩), rfl⟩
      · refine Or.inl ⟨w, ?_, rfl⟩
        simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
          mem_empty_iff_false, or_false, mem_legs_pair_iff]
        exact Or.inr ⟨hw, ht⟩
      · exact Or.inr ⟨w, (ih w).2 (Or.inr ⟨hw, ht⟩), rfl⟩

/-- The colour of a coupon with one leg on each side is its morphism. -/
theorem arrow_single {a b : C × Bool} (f : signedObj a ⟶ signedObj b) :
    Arrow.mk ((rowIso (FreeMonoidalCategory.of a)).hom ≫ f ≫
      (rowIso (FreeMonoidalCategory.of b)).inv) = Arrow.mk f :=
  congrArg Arrow.mk ((Category.id_comp _).trans (Category.comp_id f))

/-- The squares of a row of coupons: the square of a coupon squeezed into every place. -/
theorem figure_changeRow_snd : ∀ l : List (ColourChange C), (changeRow l).figure.2 =
    range fun i : Fin l.length =>
      (fun q : unitSquare => stripMap (fun y => y) l.length i 0 (RibbonDiagramB.square q),
        Arrow.mk (l.get i).map)
  | [] => by
    ext w
    simp [changeRow, RibbonDiagramB.figure, Boundary.cylinder]
  | [e] => by
    simp only [changeRow, RibbonDiagramB.figure, Prod.snd_sup, iSup_legFigure_snd, sup_eq_union,
      empty_union]
    erw [arrow_single e.map]
    ext w
    constructor
    · rintro rfl
      refine ⟨⟨0, by simp⟩, Prod.ext (funext fun q => ?_) rfl⟩
      simp [stripMap, listPlace, RibbonDiagramB.square]
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain rfl : i = 0 := by simpa using hi
      refine Prod.ext (funext fun q => ?_) rfl
      simp [stripMap, listPlace, RibbonDiagramB.square]
  | e :: e' :: l => by
    change ((RibbonDiagramB.coupon (.of e.src) (.of e.tgt) e.map).figure.map
        (Block.tube fun _ => Block.lHalf)).2 ∪
      ((changeRow (e' :: l)).figure.map (Block.tube fun _ => Block.rHalf)).2 = _
    simp only [Figure.map, figure_changeRow_snd (e' :: l), RibbonDiagramB.figure, Prod.snd_sup,
      iSup_legFigure_snd, sup_eq_union, empty_union, image_singleton]
    erw [arrow_single e.map]
    ext w
    constructor
    · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · refine ⟨⟨0, by simp⟩, Prod.ext (funext fun q => ?_) rfl⟩
        simp [stripMap, listPlace, RibbonDiagramB.square, Block.tube, Block.lHalf, Block.app_rect]
      · refine ⟨⟨i.1 + 1, by have := i.2; simp only [List.length_cons] at this ⊢; omega⟩,
          Prod.ext (funext fun q => ?_) rfl⟩
        simp [stripMap, listPlace, RibbonDiagramB.square, Block.tube, Block.app_comp,
          Block.rHalf, Block.app_rect]
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rcases i with _ | i
      · left
        refine Prod.ext (funext fun q => ?_) rfl
        simp [stripMap, listPlace, RibbonDiagramB.square, Block.tube, Block.lHalf, Block.app_rect]
      · refine Or.inr ⟨_, ⟨⟨i, by simp only [List.length_cons] at hi ⊢; omega⟩, rfl⟩,
          Prod.ext (funext fun q => ?_) rfl⟩
        simp [stripMap, listPlace, RibbonDiagramB.square, Block.tube, Block.app_comp,
          Block.rHalf, Block.app_rect]

/-- Two coupons on one straight ribbon from a signed colour back to itself, through another. -/
def changePair {a b : C × Bool} (f : signedObj a ⟶ signedObj b)
    (g : signedObj b ⟶ signedObj a) :
    RibbonDiagramB C (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of a) :=
  ((RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) f).comp
      (RibbonDiagramB.id (FreeMonoidalCategory.of b))).comp
    ((RibbonDiagramB.id (FreeMonoidalCategory.of b)).comp
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of b) (FreeMonoidalCategory.of a) g))

/-- The value of two coupons on one ribbon is the composite. -/
theorem eval_changePair [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {a b : C × Bool}
    (f : signedObj a ⟶ signedObj b) (g : signedObj b ⟶ signedObj a) :
    eval θ (changePair f g) = f ≫ g := by
  simp only [changePair, eval_comp, eval_id]
  change (f ≫ 𝟙 (signedObj b)) ≫ 𝟙 (signedObj b) ≫ g = f ≫ g
  simp

/-- The drawing of two coupons on one ribbon: the first colour near the faces, the second
between. -/
theorem mem_figure_changePair_iff {a b : C × Bool} (f : signedObj a ⟶ signedObj b)
    (g : signedObj b ⟶ signedObj a) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (changePair f g).figure.1 ↔
      (z ∈ (boundary (FreeMonoidalCategory.of a)).column ∧
          (z.1.2.2 ∈ Icc (0 : ℝ) (1 / 12) ∨ z.1.2.2 ∈ Icc (11 / 12 : ℝ) 1)) ∨
        (z ∈ (boundary (FreeMonoidalCategory.of b)).column ∧
          z.1.2.2 ∈ Icc (1 / 6 : ℝ) (5 / 6)) := by
  simp only [changePair, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    mem_legs_single_iff, Boundary.relevel_mem_column _ two_pos, relevel_height, level,
    Bool.false_eq_true, if_false, if_true, sub_zero, mem_Icc]
  constructor
  · rintro (((⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) | ⟨⟨h0, h1⟩, h⟩) |
      (⟨⟨h0, h1⟩, h⟩ | ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩))
    · exact Or.inl ⟨h, Or.inl ⟨by linarith, by linarith⟩⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inl ⟨h, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro (⟨h, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ | ⟨h, h0, h1⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨h, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))
    · rcases le_total z.1.2.2 (1 / 4) with h2 | h2
      · exact Or.inl (Or.inl (Or.inr ⟨h, by linarith, by linarith⟩))
      rcases le_total z.1.2.2 (1 / 2) with h3 | h3
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, h⟩)
      rcases le_total z.1.2.2 (3 / 4) with h4 | h4
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by linarith, by linarith⟩))

/-- The squares of two coupons on one ribbon. -/
theorem figure_changePair_snd {a b : C × Bool} (f : signedObj a ⟶ signedObj b)
    (g : signedObj b ⟶ signedObj a) :
    (changePair f g).figure.2 =
      {(fun q : unitSquare => squeeze false (squeeze false (RibbonDiagramB.square q)),
          Arrow.mk f),
        (fun q : unitSquare => squeeze true (squeeze true (RibbonDiagramB.square q)),
          Arrow.mk g)} := by
  simp [changePair, RibbonDiagramB.figure, Figure.map, iSup_legFigure_snd, Boundary.cylinder,
    Set.pair_comm]
  erw [arrow_single, arrow_single]
  rfl

end StandardForms.SkeinBaseChange

end
