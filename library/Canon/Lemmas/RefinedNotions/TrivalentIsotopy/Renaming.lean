/-
New names for the vertices and the closed components of a trivalent tangle.
-/
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Expressions
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ReadOff
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.MapColours

/-!
# New names for vertices and closed components

The numbers of the vertices and the colours of the closed components are changed in a sliced picture
of a trivalent tangle, in an expression in elementary ribbon graphs and in its drawing.

## Main definitions

* `RefinedNotions.TrivalentIsotopy.Renaming`: the changes of names.
* `RefinedNotions.TrivalentIsotopy.Renaming.layer`: simple tangles with new names.
* `RefinedNotions.TrivalentIsotopy.Renaming.graph`: expressions with new names.

## Main results

* `RefinedNotions.TrivalentIsotopy.Renaming.figure_graph`: the drawing of an expression with new names.
* `RefinedNotions.TrivalentIsotopy.Renaming.exists_reads`: the expression of a picture with new names.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB Published3 Diagram.Layered
open LatticeConjectures.Skein (IsStrictOnObjects mapSpaceFigure)

namespace RefinedNotions.TrivalentIsotopy

/-- New colours for the closed components of a trivalent tangle and new numbers for its vertices. -/
structure Renaming where
  /-- The new colour of the closed components with the number `k`. -/
  loop : ℕ → Label
  /-- The new number of the vertices with the number `n`. -/
  number : ℕ → ℕ

/-- Colours of coupons are equal when they are equal as multisets and have the same rows. -/
theorem Label.arrow_ext {a b : Arrow Label} (hl : a.left = b.left) (hr : a.right = b.right)
    (h : (a.hom : Multiset (ℕ × Bool)) = b.hom) : a = b := by
  obtain ⟨X, Y, f⟩ := a
  obtain ⟨X', Y', f'⟩ := b
  cases hl
  cases hr
  cases h
  rfl

/-- The expression of an elementary tangle. -/
def pieceGraph : (g : ElementaryTangle Label Vertex) →
    RibbonDiagramB Label (GraphReading.pieceBot _root_.id Vertex.bot g)
      (GraphReading.pieceTop _root_.id Vertex.top g)
  | .inl v => .coupon _ _ v.coupon.hom
  | .inr (.inl (V, true)) => nestedCap (.of (V, true))
  | .inr (.inl (V, false)) => nestedCap (.of (V, false))
  | .inr (.inr (.inl (V, true))) => nestedCup (.of (V, true))
  | .inr (.inr (.inl (V, false))) => nestedCup (.of (V, false))
  | .inr (.inr (.inr (a, b, true))) => .crossing (.of a) (.of b)
  | .inr (.inr (.inr (a, b, false))) => .crossingInv (.of b) (.of a)

/-- The coupons of an elementary tangle. -/
theorem couponRows_pieceGraph (g : ElementaryTangle Label Vertex) :
    couponRows (pieceGraph g) = {x | ∃ v : Vertex, g = .inl v ∧ x = v.couponRow} := by
  match g with
  | .inl v =>
    have h : (v.bot, v.top, Arrow.mk ((rowIso (row v.bot)).hom ≫ v.coupon.hom ≫
        (rowIso (row v.top)).inv)) = v.couponRow := by
      refine congrArg (fun a => (v.bot, v.top, a)) (Label.arrow_ext ?_ rfl ?_)
      · exact (by cases v.away 0 <;> rfl : signedObj (Label.edge, !v.away 0) = Label.edge)
      · exact Label.hom_comp_comp_hom (rowIso (row v.bot)) v.coupon.hom (rowIso (row v.top)).symm
    ext x
    constructor
    · exact fun hx => ⟨v, rfl, hx.trans h⟩
    · rintro ⟨_, ⟨⟩, rfl⟩
      exact h.symm
  | .inr (.inl (V, true)) => simp [pieceGraph, nestedCap, couponRows]
  | .inr (.inl (V, false)) => simp [pieceGraph, nestedCap, couponRows]
  | .inr (.inr (.inl (V, true))) => simp [pieceGraph, nestedCup, couponRows]
  | .inr (.inr (.inl (V, false))) => simp [pieceGraph, nestedCup, couponRows]
  | .inr (.inr (.inr (a, b, true))) => simp [pieceGraph, couponRows]
  | .inr (.inr (.inr (a, b, false))) => simp [pieceGraph, couponRows]

namespace Renaming

variable (ρ : Renaming)

/-! ### Pictures -/

/-- The new colour of a ribbon. -/
def label : Label → Label
  | .edge => .edge
  | .loop k => ρ.loop k

/-- An end with its new colour. -/
def strand (a : TangleEnd Label) : TangleEnd Label :=
  (ρ.label a.1, a.2)

/-- A vertex with its new number. -/
def vertex (v : Vertex) : Vertex :=
  { v with number := ρ.number v.number }

/-- An elementary tangle with the new names. -/
def piece (g : ElementaryTangle Label Vertex) : ElementaryTangle Label Vertex :=
  Sum.map ρ.vertex (Sum.map ρ.strand (Sum.map ρ.strand (Prod.map ρ.strand (Prod.map ρ.strand
    _root_.id)))) g

/-- A simple tangle with the new names. -/
def layer (l : SimpleTangle Label Vertex) : SimpleTangle Label Vertex :=
  (l.1.map ρ.strand, ρ.piece l.2.1, l.2.2.map ρ.strand)

theorem dom_piece (g : ElementaryTangle Label Vertex) :
    Piece.dom TangleEnd.flip Vertex.bot (ρ.piece g) =
      (Piece.dom TangleEnd.flip Vertex.bot g).map ρ.strand :=
  match g with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr _)) => rfl

theorem cod_piece (g : ElementaryTangle Label Vertex) :
    Piece.cod TangleEnd.flip Vertex.top (ρ.piece g) =
      (Piece.cod TangleEnd.flip Vertex.top g).map ρ.strand :=
  match g with
  | .inl _ => rfl
  | .inr (.inl _) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr _)) => rfl

theorem couponsOf_map_layer (w : List (SimpleTangle Label Vertex)) :
    couponsOf (w.map ρ.layer) = (couponsOf w).map ρ.vertex := by
  rw [couponsOf, couponsOf, List.filterMap_map, List.map_filterMap]
  refine congrArg (List.filterMap · w) (funext fun l => ?_)
  obtain ⟨p, _ | _, q⟩ := l <;> rfl

/-- A row of edges does not change. -/
theorem map_strand {s : List (TangleEnd Label)} (hs : ∀ a ∈ s, a.1 = .edge) : s.map ρ.strand = s :=
  (List.map_congr_left (g := _root_.id) fun a ha => by
    obtain ⟨_, b⟩ := a
    cases hs _ ha
    rfl).trans (List.map_id s)

/-! ### Expressions and their drawings -/

/-- The new colours of ribbons and coupons. -/
def functor : Label ⥤ Label where
  obj := ρ.label
  map f := Multiset.map (Prod.map ρ.number _root_.id) f
  map_id _ := Multiset.map_zero _
  map_comp f g := Multiset.map_add _ f g

theorem isStrictOnObjects : IsStrictOnObjects ρ.functor :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- An expression in elementary ribbon graphs with the new names. -/
noncomputable def graph : {X Y : FreeMonoidalCategory (Label × Bool)} → RibbonDiagramB Label X Y →
    RibbonDiagramB Label (DGGPR.mapRow ρ.label X) (DGGPR.mapRow ρ.label Y)
  | _, _, .id X => .id _
  | _, _, .comp f g => (graph f).comp (graph g)
  | _, _, .tensor f g => (graph f).tensor (graph g)
  | X, Y, .struct s => .struct (nonempty_hom_of_ends_eq (X := DGGPR.mapRow ρ.label X)
      (Y := DGGPR.mapRow ρ.label Y) (by rw [DGGPR.ends_mapRow, DGGPR.ends_mapRow,
        ends_eq_of_hom s])).some
  | _, _, .crossing X Y => .crossing _ _
  | _, _, .crossingInv X Y => .crossingInv _ _
  | _, _, .twist X => .twist _
  | _, _, .twistInv X => .twistInv _
  | _, _, .cup V => .cup _
  | _, _, .cap V => .cap _
  | _, _, .coupon X Y f => .coupon _ _ (ρ.functor.map f)

theorem tensorList_map : ∀ l : List Label, tensorList (l.map ρ.label) = ρ.label (tensorList l)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem endObjs_mapRow : ∀ X : FreeMonoidalCategory (Label × Bool),
    endObjs (DGGPR.mapRow ρ.label X) = (endObjs X).map ρ.label
  | .of (_, true) => rfl
  | .of (_, false) => rfl
  | .unit => rfl
  | .tensor X Y =>
    (congrArg₂ (· ++ ·) (endObjs_mapRow X) (endObjs_mapRow Y)).trans List.map_append.symm

/-- **An expression with new names is drawn by the same figure** with new colours. -/
theorem figure_graph {X Y : FreeMonoidalCategory (Label × Bool)} (T : RibbonDiagramB Label X Y) :
    (ρ.graph T).figure = mapSpaceFigure ρ.functor T.figure := by
  induction T with
  | id X => exact DGGPR.recolour_id _ _ X
  | comp f g ihf ihg => exact DGGPR.recolour_comp ihf ihg
  | tensor f g ihf ihg => exact DGGPR.recolour_tensor ihf ihg
  | struct s => exact DGGPR.recolour_struct _ _ _ s
  | crossing X Y => exact DGGPR.recolour_crossing _ _ X Y
  | crossingInv X Y => exact DGGPR.recolour_crossingInv _ _ X Y
  | twist X => exact DGGPR.recolour_twist _ _ X
  | twistInv X => exact DGGPR.recolour_twistInv _ _ X
  | cup V => exact DGGPR.recolour_cup _ _ V
  | cap V => exact DGGPR.recolour_cap _ _ V
  | coupon X Y f =>
    refine DGGPR.recolour_coupon _ _ (Label.arrow_ext ?_ ?_ ?_)
    · exact (congrArg tensorList (ρ.endObjs_mapRow X)).trans (ρ.tensorList_map _)
    · exact (congrArg tensorList (ρ.endObjs_mapRow Y)).trans (ρ.tensorList_map _)
    · exact (Label.hom_comp_comp_hom (rowIso (DGGPR.mapRow ρ.label X)) _
        (rowIso (DGGPR.mapRow ρ.label Y)).symm).trans (congrArg
          (Multiset.map (Prod.map ρ.number _root_.id))
            (Label.hom_comp_comp_hom (rowIso X) f (rowIso Y).symm)).symm

/-! ### The expression of a picture -/

theorem reads_pieceGraph (g : ElementaryTangle Label Vertex) :
    GraphReading.Reads vertexGraph ((ρ.piece g).bottom Vertex.bot) [([], ρ.piece g, [])]
      ((ρ.piece g).top Vertex.top) (Row.mk (ρ.graph (pieceGraph g))) :=
  match g with
  | .inl v => .piece (.inl (ρ.vertex v))
  | .inr (.inl (V, true)) => .cap (ρ.label V, true)
  | .inr (.inl (V, false)) => .cap (ρ.label V, false)
  | .inr (.inr (.inl (V, true))) => .cup (ρ.label V, true)
  | .inr (.inr (.inl (V, false))) => .cup (ρ.label V, false)
  | .inr (.inr (.inr (a, b, true))) => .cross (ρ.strand a) (ρ.strand b) true
  | .inr (.inr (.inr (a, b, false))) => .cross (ρ.strand a) (ρ.strand b) false

theorem ends_mapRow_row (s : List (TangleEnd Label)) :
    ends (DGGPR.mapRow ρ.label (row s)) = ends (row (s.map ρ.strand)) := by
  rw [DGGPR.ends_mapRow, GraphSlices.ends_row, GraphSlices.ends_row]
  rfl

/-- **A picture has an expression that is also one for the pictures with new names.** The
expression has the vertices of the picture as its coupons, and the colours of the maxima are among
its colours. -/
theorem exists_reads {s t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t)
    {X Y : FreeMonoidalCategory (Label × Bool)} (hX : ends X = s) (hY : ends Y = t) :
    ∃ T : RibbonDiagramB Label X Y,
      (∀ ρ : Renaming, GraphReading.Reads vertexGraph (s.map ρ.strand) (w.map ρ.layer)
        (t.map ρ.strand) (Row.mk (ρ.graph T))) ∧
        couponRows T = {x | ∃ v ∈ couponsOf w, x = v.couponRow} ∧
          ∀ l ∈ w, ∀ a, l.2.1 = .inr (.inl a) → a.1 ∈ strandColours T := by
  induction w generalizing s X with
  | nil =>
    obtain rfl : s = t := h
    let a := (nonempty_hom_of_ends_eq (hX.trans hY.symm)).some
    refine ⟨.struct a, fun ρ => ?_, by simp [couponRows, couponsOf], by simp⟩
    have h : Row.IsRebracketing (Row.mk (ρ.graph (.struct a))) := ⟨_, rfl⟩
    exact .nil (Row.mk (ρ.graph (.struct a)))
      ((DGGPR.ends_mapRow ρ.label X).trans (by rw [hX]; simp [strand]))
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨rfl, h⟩ := h
    let A : FreeMonoidalCategory (Label × Bool) := GraphReading.pieceBot _root_.id Vertex.bot g
    let B : FreeMonoidalCategory (Label × Bool) := GraphReading.pieceTop _root_.id Vertex.top g
    have hA : ends X = ends ((row p).tensor (A.tensor (row q))) := by
      have hA : ends A = ElementaryTangle.bottom Vertex.bot g :=
        (GraphReading.ends_pieceBot _root_.id g).trans (List.map_id _)
      rw [hX, ends, ends, hA, GraphSlices.ends_row, GraphSlices.ends_row, ← List.append_assoc]
      rfl
    have hB : ends ((row p).tensor (B.tensor (row q))) =
        Layer.cod TangleEnd.flip Vertex.top (p, g, q) := by
      have hB : ends B = ElementaryTangle.top Vertex.top g :=
        (GraphReading.ends_pieceTop _root_.id g).trans (List.map_id _)
      rw [ends, ends, hB, GraphSlices.ends_row, GraphSlices.ends_row, ← List.append_assoc]
      rfl
    obtain ⟨T, hT, hrow, hcol⟩ := ih h hB
    let a := (nonempty_hom_of_ends_eq hA).some
    refine ⟨(RibbonDiagramB.struct a).comp (((RibbonDiagramB.id (row p)).tensor
      ((pieceGraph g).tensor (.id (row q)))).comp T), fun ρ => ?_, ?_, ?_⟩
    · have ha : Row.IsRebracketing (Row.mk (ρ.graph (.struct a))) := ⟨_, rfl⟩
      have h₁ := (ρ.reads_pieceGraph g).whisker (p.map ρ.strand) (q.map ρ.strand)
        (ρ.ends_mapRow_row p) (ρ.ends_mapRow_row q)
      have h₂ := (h₁.comp ((hT ρ).copy (by simp [Layer.cod, ← cod_piece]; rfl)
        rfl rfl)).of_comp_left (Row.mk (ρ.graph (.struct a)))
      refine (h₂.copy ?_ ?_ rfl).agree (.of_eq ?_)
      · simp [Layer.dom, ← dom_piece]
        rfl
      · simp [Layer.whisker, layer]
      · have e {P A B Q : Row Label} (f : A ⟶ B) : 𝟙 P ⊗ₘ f ⊗ₘ 𝟙 Q = P ◁ f ▷ Q := by
          rw [id_tensorHom, tensorHom_id]
        exact congrArg (fun f => Row.mk (ρ.graph (.struct a)) ≫ f ≫ Row.mk (ρ.graph T))
          (e (Row.mk (ρ.graph (pieceGraph g))))
    · simp only [couponRows, couponRows_pieceGraph, hrow]
      ext x
      simp [couponsOf, or_and_right, exists_or]
    · rintro l (_ | ⟨_, hl⟩) ⟨V, b⟩ ha
      · obtain rfl : g = .inr (.inl (V, b)) := ha
        exact .inr (.inl (.inr (.inl (by cases b <;> simp [pieceGraph, nestedCap, strandColours]))))
      · exact .inr (.inr (hcol l hl _ ha))

end Renaming

end RefinedNotions.TrivalentIsotopy
