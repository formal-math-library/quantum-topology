/-
The value of the juxtaposition of vertical ribbons with a ribbon diagram is the value of the
diagram whiskered on the left.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorSlide
import Canon.Lemmas.RibbonGraph.EvalLaws.TensorUnionCut
import Canon.Lemmas.RibbonGraph.Tail.Follow
import Canon.Lemmas.RibbonGraph.TubeAlgebra

/-!
# Vertical ribbons on the left of a ribbon diagram

Let `V` be a ribbon category, `F` a diagram of vertical ribbons over a centred boundary `X` and
`G` a `V`-coloured ribbon diagram without annular ribbons between centred boundaries. The value
of the juxtaposition of `F` and `G` is the value of `G` whiskered on the left by the evaluation
of `X`, between the tensorators of the evaluation of objects.

The diagram `G` is moved into the half `y > 1 / 2` of the cube, where it has a cutting. The
diagram and the bands of the cutting lie on the side `y > m` of a plane, for some `m > 0`, and
the vertical ribbons are moved to the side `y < m`. There the cutting of `G` is a cutting of the
union, which gives the value of the union. The two moves are slides of diagrams along paths of
blocks, which do not change the value.

## Main results

* `RibbonGraphB.Boundary.pointList_moveBy`, `RibbonGraphB.Boundary.colWord_moveBy`: a boundary
  moved by a rectangle is read in the same order.
* `RibbonGraphB.Diagram.TailSystem.exists_pos_lt`: a diagram and the bands of a system of tails
  lie on the side `y > m` of a plane, for some `m > 0`.
* `RibbonGraphB.Diagram.IsTensor.val_eq_whiskerLeft`: the value of the juxtaposition of
  vertical ribbons with a diagram.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open scoped ContDiff

universe v u

noncomputable section

namespace Autonomous

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {L : Type*} (o : L → V)

/-- A morphism that is, between comparisons of its source and target with tensor products of
lists, a left whiskering of a conjugate of a second morphism, for lists and comparisons given up
to equality, is the left whiskering of the second morphism between the comparisons of the
concatenated lists. -/
theorem whiskerLeft_of_castIso {Xw Ww Aw A'w Bw B'w XA Xb XB Yb : List L}
    {PXA PXb PYb PXB PA PA' PB PB' : V} (ιXA : PXA ≅ listObj o XA) (ιXb : PXb ≅ listObj o Xb)
    (ιYb : PYb ≅ listObj o Yb) (ιXB : PXB ≅ listObj o XB) (ιA : PA ≅ listObj o Aw)
    (ιA' : PA' ≅ listObj o A'w) (ιB : PB ≅ listObj o Bw) (ιB' : PB' ≅ listObj o B'w)
    (hW : Ww = Xw) (hA : A'w = Aw) (hB : Bw = B'w) (e₁ : XA = Xb) (hXb : Xb = Ww ++ A'w)
    (e₂ : Yb = XB) (hYb : Yb = Ww ++ B'w) (hXA : XA = Xw ++ Aw) (hXB : XB = Xw ++ Bw)
    {u₁ : PXA ⟶ PXb} {u₂ : PYb ⟶ PXB} {u₃ : PA' ⟶ PA} {u₄ : PB ⟶ PB'} {hval : PXA ⟶ PXB}
    {gval : PA ⟶ PB} {g'val : PA' ⟶ PB'} {pval : PXb ⟶ PYb}
    (c1 : ιXA.hom ≫ (castIso o e₁).hom ≫ ιXb.inv = u₁)
    (c2 : ιYb.hom ≫ (castIso o e₂).hom ≫ ιXB.inv = u₂)
    (c3 : ιA'.hom ≫ (castIso o hA).hom ≫ ιA.inv = u₃)
    (c4 : ιB.hom ≫ (castIso o hB).hom ≫ ιB'.inv = u₄)
    (hH : hval = u₁ ≫ pval ≫ u₂) (hG' : g'val = u₃ ≫ gval ≫ u₄)
    (hP : pval = ιXb.hom ≫ (castIso o hXb).hom ≫ (appIso o Ww A'w).hom ≫
      listObj o Ww ◁ (ιA'.inv ≫ g'val ≫ ιB'.hom) ≫ (appIso o Ww B'w).inv ≫
        (castIso o hYb).inv ≫ ιYb.inv) :
    ιXA.inv ≫ hval ≫ ιXB.hom =
      (castIso o hXA).hom ≫ (appIso o Xw Aw).hom ≫ listObj o Xw ◁ (ιA.inv ≫ gval ≫ ιB.hom) ≫
        (appIso o Xw Bw).inv ≫ (castIso o hXB).inv := by
  subst hW hA hB hXb e₁ hXB e₂ c1 c2 c3 c4 hH hG' hP
  simp

end Autonomous

namespace RibbonGraphB

namespace Boundary

variable {C : Type u}

/-- The points of a boundary moved by a rectangle are read in the same order. -/
theorem pointList_moveBy (A : Boundary C) {m : Block} (hr : m.IsRect) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    (A.moveBy m hdet hm).pointList = A.pointList.map (movePt m) := by
  refine (eq_pointList _ ?_ ?_).symm
  · rw [List.pairwise_map]
    refine A.pairwise_pointList.imp ?_
    intro a b hab
    obtain ⟨h1, h2, h3, h4, -⟩ := hr
    simp only [Before, movePt, Block.app_fst, Block.app_snd, h1, h2] at hab ⊢
    rcases hab with h | ⟨h, h'⟩
    · left
      nlinarith
    · right
      exact ⟨by rw [h]; ring, by nlinarith⟩
  · intro a
    simp only [List.mem_map, mem_pointList]
    rfl

/-- A boundary moved by a rectangle has the same word of colours. -/
theorem colWord_moveBy (A : Boundary C) {m : Block} (hr : m.IsRect) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) : (A.moveBy m hdet hm).colWord = A.colWord := by
  rw [colWord, pointList_moveBy A hr, List.map_map]
  rfl

/-- A centred boundary moved by a block that keeps the first coordinate and the first coordinate
direction is centred. -/
theorem IsCentred.moveBy {A : Boundary C} (hA : A.IsCentred) {m : Block} (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) (hx : ∀ p, (m.app p).1 = p.1)
    (hl : m.lin (1, 0) = (1, 0)) : (A.moveBy m hdet hm).IsCentred := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨h1, h2⟩ := hA a ha
  exact ⟨by rw [hx]; exact h1, by
    show m.lin a.2.1 = (1, 0)
    rw [h2, hl]⟩

end Boundary

variable {C : Type u} [Category.{v} C]

/-- The vertical ribbons over a moved boundary are the vertical ribbons over the boundary, moved
at all heights. -/
theorem Boundary.cylinder_moveBy (A : Boundary C) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    (A.moveBy m hdet hm).cylinder = A.tubeFigure fun _ => m := by
  have h := Boundary.cylinder_eq_iSup (fun _ : Unit => A) (fun _ => m) (X := A.moveBy m hdet hm)
    (by
      rw [iUnion_const]
      rfl)
  rw [h, iSup_const]

variable [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

/-- A diagram and the bands of a system of tails of it lie on the side `y > m` of a plane, for
some `m > 0`. -/
theorem TailSystem.exists_pos_lt (τ : D.TailSystem) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 2 ∧ (∀ p ∈ D.support, m < p.2.1) ∧
      ∀ c, ∀ q ∈ (τ c).band, m < ((τ c).chart q).2.1 := by
  have hKc : IsCompact (D.support ∪ ⋃ c, (τ c).chart '' (τ c).band) :=
    D.isCompact_support.union (isCompact_iUnion fun c =>
      (τ c).isCompact_band.image (τ c).chart_contDiff.continuous)
  have hpos : ∀ p ∈ D.support ∪ ⋃ c, (τ c).chart '' (τ c).band, 0 < p.2.1 := by
    rintro p (hp | hp)
    · exact (D.fst_mem_openSquare_of_mem_support hp).2.1
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      by_cases h : -(τ c).depth < q.2
      · exact ((τ c).chart_mem_openCube q hq h).1.2.1
      · have hq2 : q.2 = -(τ c).depth := le_antisymm (not_lt.1 h) hq.2.1
        rw [(τ c).chart_foot q (by rw [hq2]; linarith [(τ c).margin_pos])]
        show 0 < (τ c).shift + q.1
        linarith [(τ c).foot_pos, hq.1.1]
  rcases (D.support ∪ ⋃ c, (τ c).chart '' (τ c).band).eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1 / 2, by norm_num, le_rfl, fun p hp => ?_, fun c q hq => ?_⟩
    · exact absurd (show p ∈ D.support ∪ ⋃ c, (τ c).chart '' (τ c).band from Or.inl hp)
        (by rw [hKe]; exact notMem_empty p)
    · exact absurd (show (τ c).chart q ∈ D.support ∪ ⋃ c, (τ c).chart '' (τ c).band from
        Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)) (by rw [hKe]; exact notMem_empty _)
  · obtain ⟨p₀, hp₀, hmin⟩ := hKc.exists_isMinOn hKne
      (continuous_fst.comp continuous_snd).continuousOn
    have h0 := hpos p₀ hp₀
    have key : ∀ p ∈ D.support ∪ ⋃ c, (τ c).chart '' (τ c).band,
        min (p₀.2.1 / 2) (1 / 2) < p.2.1 := fun p hp =>
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (half_lt_self h0) (hmin hp))
    exact ⟨min (p₀.2.1 / 2) (1 / 2), lt_min (half_pos h0) (by norm_num), min_le_right _ _,
      fun p hp => key p (Or.inl hp),
      fun c q hq => key _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))⟩

end Diagram

/-! ### The value of the juxtaposition -/

section Value

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

attribute [local instance] Boundary.finite_pts

namespace Diagram

variable {X A B : Boundary V}

/-- **The value of vertical ribbons on the left of a diagram.** Let `F` be a diagram of vertical
ribbons over a centred boundary `X` and `G` a diagram without annular ribbons between centred
boundaries. The value of the juxtaposition `H` of `F` and `G` is the value of `G` whiskered on
the left by the evaluation of `X`, between the tensorators of the evaluation of objects. -/
theorem IsTensor.val_eq_whiskerLeft {F : Diagram X X} {G : Diagram A B}
    {H : Diagram (X.tensor A) (X.tensor B)} (hT : F.IsTensor G H) (hF : F.IsVertical)
    (hG : ∀ r, G.graph.annular r = false) (hX : X.IsCentred) (hA : A.IsCentred)
    (hB : B.IsCentred) (h : (X.tensor A).IsCentred) (h' : (X.tensor B).IsCentred) :
    H.val hθ h h' =
      (Boundary.evalObjTensor X A).inv ≫ X.evalObj ◁ G.val hθ hA hB ≫
        (Boundary.evalObjTensor X B).hom := by
  -- the vertical ribbons and the juxtaposition have no annular ribbon
  have hFmono : F.IsMonotone := fun r _ hs =>
    F.upright_of_figure (by
      rw [show F.figure = X.cylinder from hF]
      exact hX.upright_cylinder) r hs
  have hHann : ∀ r, H.graph.annular r = false := hT.annular_eq_false hFmono.annular_eq_false hG
  -- the diagram `G` in the half `y > 1 / 2`
  have hrR : Block.rHalf.IsRect := Block.isRect_rHalf
  have hdetR : 0 < Block.rHalf.det := by
    rw [Block.rHalf, Block.det_rect]
    norm_num
  have hmR : ∀ p ∈ openSquare, Block.rHalf.app p ∈ openSquare := fun p hp => hrR.app_mem hp
  have hlR : Block.rHalf.lin (1, 0) = (1, 0) := by
    rw [Block.rHalf, Block.lin_rect]
    simp
  obtain ⟨A', B', G', hA'pts, hB'pts, hA'c, hB'c, hA'w, hB'w, hG'fig, hG'ann⟩ :
      ∃ (A' B' : Boundary V) (G' : Diagram A' B'),
        A'.pts = Boundary.movePt Block.rHalf '' A.pts ∧
        B'.pts = Boundary.movePt Block.rHalf '' B.pts ∧ A'.IsCentred ∧ B'.IsCentred ∧
        A'.colWord = A.colWord ∧ B'.colWord = B.colWord ∧
        G'.figure = G.figure.map (Block.tube fun _ => Block.rHalf) ∧
        ∀ r, G'.graph.annular r = false :=
    ⟨_, _, G.moveBy Block.rHalf hdetR hmR, rfl, rfl,
      hA.moveBy hdetR hmR Block.app_fst_rHalf hlR, hB.moveBy hdetR hmR Block.app_fst_rHalf hlR,
      A.colWord_moveBy hrR hdetR hmR, B.colWord_moveBy hrR hdetR hmR,
      G.figure_moveBy Block.rHalf hdetR hmR, hG⟩
  have hgt : ∀ (A₀ A₁ : Boundary V), A₁.pts = Boundary.movePt Block.rHalf '' A₀.pts →
      ∀ a ∈ A₁.pts, (1 / 2 : ℝ) < a.1.2 := by
    intro A₀ A₁ e a ha
    rw [e] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have := (A₀.mem_openSquare a₀ ha₀).2.1
    simp only [Boundary.movePt, Block.rHalf, Block.app_rect]
    linarith
  -- a cutting of it, and a plane on the left of the diagram and of the bands of the cutting
  obtain ⟨Xc⟩ := G'.nonempty_cutting
  have hXc := val_eq_cutting_val hθ hG'ann hA'c hB'c Xc
  obtain ⟨m, hm0, hm1, hGm, hbandm⟩ := Xc.tails.exists_pos_lt
  -- the vertical ribbons on the left of the plane
  have hrθ : (Block.rect 0 1 0 m).IsRect :=
    Block.isRect_rect one_pos hm0 le_rfl (by norm_num) le_rfl (by linarith)
  have hdetθ : 0 < (Block.rect 0 1 0 m).det := by
    rw [Block.det_rect]
    linarith
  have hmθ : ∀ p ∈ openSquare, (Block.rect 0 1 0 m).app p ∈ openSquare :=
    fun p hp => hrθ.app_mem hp
  have hxθ : ∀ p, ((Block.rect 0 1 0 m).app p).1 = p.1 := fun p => by
    rw [Block.app_rect]
    simp
  have hlθ : (Block.rect 0 1 0 m).lin (1, 0) = (1, 0) := by
    rw [Block.lin_rect]
    simp
  obtain ⟨W, S, hWpts, hWc, hWw, hSfig, hSfig', hSann⟩ :
      ∃ (W : Boundary V) (S : Diagram W W),
        W.pts = Boundary.movePt (Block.rect 0 1 0 m) '' X.pts ∧ W.IsCentred ∧
        W.colWord = X.colWord ∧ S.figure = W.cylinder ∧
        S.figure = F.figure.map (Block.tube fun _ => Block.rect 0 1 0 m) ∧
        ∀ r, S.graph.annular r = false :=
    ⟨_, F.moveBy (Block.rect 0 1 0 m) hdetθ hmθ, rfl, hX.moveBy hdetθ hmθ hxθ hlθ,
      X.colWord_moveBy hrθ hdetθ hmθ, by
        rw [figure_moveBy, show F.figure = X.cylinder from hF, Boundary.cylinder_moveBy]
        rfl, F.figure_moveBy _ hdetθ hmθ, hFmono.annular_eq_false⟩
  have hS0 : S.graph.coupons = 0 := S.coupons_eq_zero_of_figure (by
    rw [hSfig]
    rfl)
  have hWlt : ∀ a ∈ W.pts, a.1.2 < m := by
    intro a ha
    rw [hWpts] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have := (X.mem_openSquare a₀ ha₀).2.2
    simp only [Boundary.movePt, Block.app_rect]
    nlinarith
  have hSlt : ∀ p ∈ S.support, p.2.1 < m := by
    rintro p (hp | hp)
    · have h1 : p ∈ (fun z => z.1) '' S.figure.1 := by
        rw [image_fst_figure]
        exact hp
      obtain ⟨z, hz, rfl⟩ := h1
      rw [hSfig] at hz
      obtain ⟨a, ha, e⟩ := W.exists_eq_of_mem_cylinder hz
      rw [e]
      exact hWlt a ha
    · obtain ⟨c, -⟩ := mem_iUnion.1 hp
      exact (Fin.cast hS0 c).elim0
  have hdisj : Disjoint G'.support S.support :=
    disjoint_left.2 fun p hp hp' => by linarith [hGm p hp, hSlt p hp']
  -- the path of the two strips, from the two halves to the strip on the left and the right half
  have hyL : Block.YBelow Block.lHalf Block.rHalf := by
    norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.rect]
  have hyθ : Block.YBelow (Block.rect 0 1 0 m) Block.rHalf := by
    simp only [Block.YBelow, Block.rHalf, Block.rect]
    linarith
  have hc₀ : Block.IsStrip ![Block.lHalf, Block.rHalf] := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · fin_cases j
      · exact Block.isRect_lHalf
      · exact hrR
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hyL
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  have hc₁ : Block.IsStrip ![Block.rect 0 1 0 m, Block.rHalf] := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · fin_cases j
      · exact hrθ
      · exact hrR
    · fin_cases i <;> fin_cases j
      · exact absurd hij (lt_irrefl _)
      · exact hyθ
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  have hP := Block.isPath_slide_of_isStrip hc₀ hc₁
  have hsl0 : ∀ n n' : Block, Block.slide n n' 0 = n := fun _ _ =>
    Block.slide_of_le (by norm_num)
  have hsl1 : ∀ n n' : Block, Block.slide n n' 1 = n' := fun _ _ =>
    Block.slide_of_ge (by norm_num)
  have hx : ∀ (t : ℝ) (j : Fin 2) (p : ℝ × ℝ),
      ((Block.slide (![Block.lHalf, Block.rHalf] j) (![Block.rect 0 1 0 m, Block.rHalf] j)
        t).app p).1 = p.1 := by
    intro t j p
    refine Block.app_fst_slide ?_ ?_ t p
    · fin_cases j
      · exact Block.app_fst_lHalf
      · exact Block.app_fst_rHalf
    · fin_cases j
      · exact hxθ
      · exact Block.app_fst_rHalf
  -- the boundaries at the end of the path
  obtain ⟨Xb, hXb⟩ : ∃ Xb : Boundary V, Xb.pts = ⋃ j, Boundary.movePt
      (Block.slide (![Block.lHalf, Block.rHalf] j) (![Block.rect 0 1 0 m, Block.rHalf] j) 1) ''
        (![X, A] j).pts :=
    ⟨(tubePoints ![X, A] hP).boundary 1, tubePoints_boundary _ hP 1⟩
  obtain ⟨Yb, hYb⟩ : ∃ Yb : Boundary V, Yb.pts = ⋃ j, Boundary.movePt
      (Block.slide (![Block.lHalf, Block.rHalf] j) (![Block.rect 0 1 0 m, Block.rHalf] j) 1) ''
        (![X, B] j).pts :=
    ⟨(tubePoints ![X, B] hP).boundary 1, tubePoints_boundary _ hP 1⟩
  have hXb' : Xb.pts = A'.pts ∪ W.pts := by
    rw [hXb, hA'pts, hWpts]
    ext a
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union, hsl1]
    exact or_comm
  have hYb' : Yb.pts = B'.pts ∪ W.pts := by
    rw [hYb, hB'pts, hWpts]
    ext a
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union, hsl1]
    exact or_comm
  have hXbc : Xb.IsCentred := fun a ha => by
    rw [hXb'] at ha
    rcases ha with ha | ha
    · exact hA'c a ha
    · exact hWc a ha
  have hYbc : Yb.IsCentred := fun a ha => by
    rw [hYb'] at ha
    rcases ha with ha | ha
    · exact hB'c a ha
    · exact hWc a ha
  have hwXb : Xb.colWord = W.colWord ++ A'.colWord :=
    Boundary.colWord_eq_append (by rw [hXb', union_comm]) hWlt
      fun a ha => lt_of_le_of_lt hm1 (hgt A A' hA'pts a ha)
  have hwYb : Yb.colWord = W.colWord ++ B'.colWord :=
    Boundary.colWord_eq_append (by rw [hYb', union_comm]) hWlt
      fun a ha => lt_of_le_of_lt hm1 (hgt B B' hB'pts a ha)
  -- the union of the moved diagram and the moved vertical ribbons, and its value
  have hPfig := figure_union G' S hdisj hXb' hYb'
  have hPann : ∀ r, (G'.union S hdisj hXb' hYb').graph.annular r = false := by
    intro r
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · show Fin.addCases G'.graph.annular S.graph.annular (Fin.castAdd _ r) = false
      rw [Fin.addCases_left]
      exact hG'ann r
    · show Fin.addCases G'.graph.annular S.graph.annular (Fin.natAdd _ r) = false
      rw [Fin.addCases_right]
      exact hSann r
  have hPval := (G'.extensionUnion S hdisj hXb' hYb' hS0).val_eq_whiskerLeft hθ (W := W)
    (by rw [furtherFigure_extensionUnion, hSfig]) (by rw [hXb', union_comm]) hm0 (by linarith)
    hWlt hGm Xc hbandm hPann hA'c hB'c hWc hXbc hYbc hwXb hwYb
  -- the slide of the two diagrams along the path
  have hwX1 : (X.tensor A).pointList.map Boundary.ptObj = Xb.pointList.map Boundary.ptObj := by
    rw [Boundary.map_ptObj_pointList, Boundary.map_ptObj_pointList, Boundary.colWord_tensor,
      hwXb, hWw, hA'w]
  have hwY1 : (X.tensor B).pointList.map Boundary.ptObj = Yb.pointList.map Boundary.ptObj := by
    rw [Boundary.map_ptObj_pointList, Boundary.map_ptObj_pointList, Boundary.colWord_tensor,
      hwYb, hWw, hB'w]
  have hs1 := val_comp_eqToHom_of_tubes hθ (Diagram.pair F G) hP hx
    (by
      intro j
      fin_cases j
      · exact hX
      · exact hA)
    (by
      intro j
      fin_cases j
      · exact hX
      · exact hB)
    h hXbc h' hYbc
    (by
      simp only [hsl0]
      exact Boundary.tensor_pts_eq_iUnion X A)
    hXb
    (by
      simp only [hsl0]
      exact Boundary.tensor_pts_eq_iUnion X B)
    hYb (T := H) (T' := G'.union S hdisj hXb' hYb')
    (by
      simp only [hsl0]
      exact Diagram.isTensor_iff.1 hT)
    (by
      simp only [hsl1]
      rw [iSup_fin_two, hPfig, hG'fig, hSfig', sup_comm]
      rfl)
    hHann hPann hwX1 hwY1
  -- the slide of the diagram `G` into the half `y > 1 / 2`
  have hwA : A.pointList.map Boundary.ptObj = A'.pointList.map Boundary.ptObj := by
    rw [Boundary.map_ptObj_pointList, Boundary.map_ptObj_pointList, hA'w]
  have hwB : B.pointList.map Boundary.ptObj = B'.pointList.map Boundary.ptObj := by
    rw [Boundary.map_ptObj_pointList, Boundary.map_ptObj_pointList, hB'w]
  have hs2 := val_comp_eqToHom_of_tubes hθ (fun _ : Fin 1 => G)
    (Block.isPath_slide_of_isStrip (Block.isStrip_single Block.isRect_one)
      (Block.isStrip_single hrR))
    (fun t _ p => Block.app_fst_slide (fun p => by rw [Block.app_one]) Block.app_fst_rHalf t p)
    (fun _ => hA) (fun _ => hB) hA hA'c hB hB'c
    (by
      rw [hsl0]
      exact A.pts_eq_iUnion_one)
    (by rw [hsl1, iUnion_const, hA'pts])
    (by
      rw [hsl0]
      exact B.pts_eq_iUnion_one)
    (by rw [hsl1, iUnion_const, hB'pts]) (T := G) (T' := G')
    (by rw [hsl0, iSup_const, Block.tube_one, Figure.map_id])
    (by rw [hsl1, iSup_const, hG'fig])
    hG hG'ann hwA hwB
  -- the algebra of the comparisons
  have M := whiskerLeft_of_castIso signedObj (X.tensor A).evalObjIso Xb.evalObjIso
    Yb.evalObjIso (X.tensor B).evalObjIso A.evalObjIso A'.evalObjIso B.evalObjIso
    B'.evalObjIso hWw hA'w hB'w.symm
    ((Boundary.colWord_tensor X A).trans (by rw [hwXb, hWw, hA'w])) hwXb
    (hwYb.trans (by rw [hWw, hB'w, Boundary.colWord_tensor])) hwYb
    (Boundary.colWord_tensor X A) (Boundary.colWord_tensor X B)
    (Boundary.evalObjIso_hom_castIso_inv _ (congrArg tensorList hwX1))
    (Boundary.evalObjIso_hom_castIso_inv _ (congrArg tensorList hwY1).symm)
    (Boundary.evalObjIso_hom_castIso_inv _ (congrArg tensorList hwA).symm)
    (Boundary.evalObjIso_hom_castIso_inv _ (congrArg tensorList hwB))
    (hval := H.val hθ h h') (gval := G.val hθ hA hB) (g'val := G'.val hθ hA'c hB'c)
    (pval := (G'.union S hdisj hXb' hYb').val hθ hXbc hYbc)
    (by rw [← Category.assoc, ← hs1, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id])
    (by rw [hs2, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
    (by rw [hPval, hXc])
  have key := tensorHom_of_conj (Boundary.evalObjTensor X A) (Boundary.evalObjTensor X B)
    (X.tensor A).evalObjIso (X.tensor B).evalObjIso X.evalObjIso A.evalObjIso X.evalObjIso
    B.evalObjIso
    (castIso signedObj (Boundary.colWord_tensor X A) ≪≫ appIso signedObj X.colWord A.colWord)
    (castIso signedObj (Boundary.colWord_tensor X B) ≪≫ appIso signedObj X.colWord B.colWord)
    ((X.tensor A).evalObjIso.inv ≫ H.val hθ h h' ≫ (X.tensor B).evalObjIso.hom)
    (𝟙 (listObj signedObj X.colWord)) (A.evalObjIso.inv ≫ G.val hθ hA hB ≫ B.evalObjIso.hom)
    (by simpa using Boundary.evalObjIso_tensor X A)
    (by simpa using Boundary.evalObjIso_tensor X B) (by simpa using M)
  simpa using key

end Diagram

end Value

end RibbonGraphB

end
