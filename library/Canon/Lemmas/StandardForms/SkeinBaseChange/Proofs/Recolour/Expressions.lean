/-
The standard expression of a coupon and the expression that changes the colours of its legs.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.RowExpr
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Rows

/-!
# A coupon between two rows of little coupons

In the standard expression of a coupon the legs are straight near the faces. When a row of little
coupons is put on the legs on either side the drawing changes in colours alone, and the value is
the composite with the tensor products of the morphisms.

## Main definitions

* `StandardForms.SkeinBaseChange.stepExpr`: the coupon between two rows of little coupons.

## Main results

* `StandardForms.SkeinBaseChange.eval_standardCoupon`, `eval_stepExpr`: the values.
* `StandardForms.SkeinBaseChange.mem_figure_standardCoupon_iff`, `mem_figure_stepExpr_iff`,
  `figure_standardCoupon_snd`, `figure_stepExpr_snd`: the drawings.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein

universe v u v' u'

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The coloured points of the legs of a coupon squeezed between the heights `1/4` and `1/2`. -/
def couponMiddlePoints (X Y : FreeMonoidalCategory (C × Bool)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | relevel (4 * z.1.2.2 - 1) 4 z ∈
    (⨆ w ∈ (places X).zip (ends X), legFigure false w.1 w.2).1 ∪
      (⨆ w ∈ (places Y).zip (ends Y), legFigure true w.1 w.2).1}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The middle part lies between the heights `1/4` and `1/2`. -/
theorem height_of_mem_couponMiddlePoints {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ couponMiddlePoints X Y) : z.1.2.2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  rcases hz with h | h
  · obtain ⟨h0, h1⟩ := height_of_mem_legs false X h
    simp only [relevel_height, Bool.false_eq_true, if_false] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h0, h1⟩ := height_of_mem_legs true Y h
    simp only [relevel_height, if_true] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- The value of the standard expression of a coupon is its morphism. -/
theorem eval_standardCoupon [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : eval θ (standardCoupon f) = f := by
  simp [standardCoupon, eval_comp, eval_id, eval_coupon]

/-- The coloured points of the standard expression of a coupon. -/
theorem mem_figure_standardCoupon_iff (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (standardCoupon f).figure.1 ↔
      (z ∈ (boundary X).column ∧ z.1.2.2 ∈ Icc (0 : ℝ) (1 / 4)) ∨ z ∈ couponMiddlePoints X Y ∨
        (z ∈ (boundary Y).column ∧ z.1.2.2 ∈ Icc (1 / 2 : ℝ) 1) := by
  simp only [standardCoupon, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    relevel_relevel, relevel_height, level,
    Boundary.relevel_mem_column _ (by norm_num : (0 : ℝ) < 2 * 2),
    Bool.false_eq_true, if_false, if_true, sub_zero, couponMiddlePoints, mem_ofPred_eq, mem_Icc]
  norm_num
  constructor
  · rintro ((⟨⟨h0, h1⟩, h⟩ | h) | ⟨⟨h0, h1⟩, h⟩ | ⟨⟨h0, h1⟩, h⟩)
    · exact Or.inl ⟨h, by constructor <;> linarith⟩
    · exact Or.inr (Or.inl (by convert h using 3 <;> ring))
    · exact Or.inr (Or.inr ⟨h, by constructor <;> linarith⟩)
    · exact Or.inr (Or.inr ⟨h, by constructor <;> linarith⟩)
  · rintro (⟨h, h0, h1⟩ | h | ⟨h, h0, h1⟩)
    · exact Or.inl (Or.inl ⟨⟨by linarith, by linarith⟩, h⟩)
    · exact Or.inl (Or.inr (by convert h using 3 <;> ring))
    · rcases le_total z.1.2.2 (3 / 4) with h2 | h2
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨by linarith, by linarith⟩, h⟩)

/-- The square of the standard expression of a coupon. -/
theorem figure_standardCoupon_snd (l l' : List (C × Bool))
    (f : RibbonDiagramB.obj (listRow l) ⟶ RibbonDiagramB.obj (listRow l')) :
    (standardCoupon f).figure.2 = {(fun q : unitSquare => standardSquare q, Arrow.mk f)} := by
  simp [standardCoupon, RibbonDiagramB.figure, Figure.map, iSup_legFigure_snd, Boundary.cylinder,
    arrow_coupon_listRow]
  rfl

/-- A coupon between two rows of little coupons. -/
def stepExpr (b t : List (ColourChange C))
    (f : RibbonDiagramB.obj (tgtRow b) ⟶ RibbonDiagramB.obj (srcRow t)) :
    RibbonDiagramB C (srcRow b) (tgtRow t) :=
  ((changeRow b).comp (RibbonDiagramB.coupon (tgtRow b) (srcRow t) f)).comp
    ((RibbonDiagramB.id (srcRow t)).comp (changeRow t))

/-- The value of a coupon between two rows of little coupons. -/
theorem eval_stepExpr [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) (b t : List (ColourChange C))
    (f : RibbonDiagramB.obj (tgtRow b) ⟶ RibbonDiagramB.obj (srcRow t)) :
    eval θ (stepExpr b t f) = changeMorphism b ≫ f ≫ changeMorphism t := by
  simp [stepExpr, eval_comp, eval_id, eval_coupon, eval_changeRow]

/-- The coloured points of a coupon between two rows of little coupons. -/
theorem mem_figure_stepExpr_iff (b t : List (ColourChange C))
    (f : RibbonDiagramB.obj (tgtRow b) ⟶ RibbonDiagramB.obj (srcRow t))
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (stepExpr b t f).figure.1 ↔
      (z ∈ (boundary (srcRow b)).column ∧ z.1.2.2 ∈ Icc (0 : ℝ) (1 / 12)) ∨
        (z ∈ (boundary (tgtRow b)).column ∧ z.1.2.2 ∈ Icc (1 / 6 : ℝ) (1 / 4)) ∨
        z ∈ couponMiddlePoints (tgtRow b) (srcRow t) ∨
        (z ∈ (boundary (srcRow t)).column ∧ z.1.2.2 ∈ Icc (1 / 2 : ℝ) (5 / 6)) ∨
        (z ∈ (boundary (tgtRow t)).column ∧ z.1.2.2 ∈ Icc (11 / 12 : ℝ) 1) := by
  simp only [stepExpr, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, mem_empty_iff_false, or_false, Boundary.mem_cylinder_iff,
    mem_figure_changeRow_iff, relevel_relevel, relevel_height, level,
    Bool.false_eq_true, if_false, if_true, sub_zero, couponMiddlePoints, mem_ofPred_eq, mem_Icc,
    Boundary.relevel_mem_column _ (by norm_num : (0 : ℝ) < 2 * 2)]
  norm_num
  constructor
  · rintro (((⟨h, h0, h1⟩ | ⟨h, h0, h1⟩) | h) | ⟨⟨h0, h1⟩, h⟩ | ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩)
    · exact Or.inl ⟨h, by constructor <;> linarith⟩
    · exact Or.inr (Or.inl ⟨h, by constructor <;> linarith⟩)
    · exact Or.inr (Or.inr (Or.inl (by convert h using 3 <;> ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by constructor <;> linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by constructor <;> linarith⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by constructor <;> linarith⟩)))
  · rintro (⟨h, h0, h1⟩ | ⟨h, h0, h1⟩ | h | ⟨h, h0, h1⟩ | ⟨h, h0, h1⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨h, by linarith, by linarith⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨h, by linarith, by linarith⟩))
    · exact Or.inl (Or.inr (by convert h using 3 <;> ring))
    · rcases le_total z.1.2.2 (3 / 4) with h2 | h2
      · exact Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, by linarith, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, by linarith, by linarith⟩))

/-- A square squeezed twice into a quarter of the heights, in the place of an entry. -/
def quarterSquare (upper : Bool) (n i : ℕ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeeze upper (squeeze upper (stripMap (fun y => y) n i 0 (RibbonDiagramB.square q)))

/-- The squares of a coupon between two rows of little coupons. -/
theorem figure_stepExpr_snd (b t : List (ColourChange C))
    (f : RibbonDiagramB.obj (tgtRow b) ⟶ RibbonDiagramB.obj (srcRow t)) :
    (stepExpr b t f).figure.2 = ((range fun i : Fin b.length =>
          (fun q : unitSquare => quarterSquare false b.length i q, Arrow.mk (b.get i).map)) ∪
        {(fun q : unitSquare => standardSquare q, Arrow.mk f)}) ∪
      range fun i : Fin t.length =>
        (fun q : unitSquare => quarterSquare true t.length i q, Arrow.mk (t.get i).map) := by
  simp only [stepExpr, RibbonDiagramB.figure, Figure.map, Prod.snd_sup, iSup_legFigure_snd,
    figure_changeRow_snd, Boundary.cylinder, sup_eq_union, image_union, image_empty, empty_union,
    image_singleton, ← range_comp]
  rw [show Arrow.mk ((rowIso (tgtRow b)).hom ≫ f ≫ (rowIso (srcRow t)).inv) = Arrow.mk f from
    arrow_coupon_listRow _ _ f]
  rfl

section Map

variable {V : Type u'} [Category.{v'} V] (F : C ⥤ V)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Changing the height commutes with carrying the colour along. -/
theorem relevel_mapPoint (s d : ℝ) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    relevel s d (mapPoint F w) = mapPoint F (relevel s d w) := rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The middle part in carried colours. -/
theorem couponMiddlePoints_mapSigned (l l' : List (C × Bool)) :
    couponMiddlePoints (listRow (l.map (mapSigned F))) (listRow (l'.map (mapSigned F))) =
      mapPoint F '' couponMiddlePoints (listRow l) (listRow l') := by
  simp only [couponMiddlePoints, ← mapRow_listRow, legs_mapRow]
  ext z
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ : relevel (4 * z.1.2.2 - 1) 4 z ∈ mapPoint F ''
        ((⨆ v ∈ (places (listRow l)).zip (ends (listRow l)), legFigure false v.1 v.2).1 ∪
          (⨆ v ∈ (places (listRow l')).zip (ends (listRow l')), legFigure true v.1 v.2).1) := by
      rw [image_union]
      exact h
    have hw1 : w.1.2.2 = 4 * z.1.2.2 - 1 :=
      (congrArg (fun v : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V => v.1.2.2) he).trans
        (relevel_height _ _ _)
    refine ⟨relevel z.1.2.2 (1 / 4) w, ?_, ?_⟩
    · rw [mem_ofPred_eq]
      rwa [relevel_height, relevel_relevel, relevel_eq_self w hw1.symm (by norm_num)]
    · rw [← relevel_mapPoint, he, relevel_relevel, relevel_eq_self z rfl (by norm_num)]
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ofPred_eq, relevel_mapPoint]
    exact (image_union (mapPoint F) _ _).subset (mem_image_of_mem _ hw)

end Map

end StandardForms.SkeinBaseChange

end
