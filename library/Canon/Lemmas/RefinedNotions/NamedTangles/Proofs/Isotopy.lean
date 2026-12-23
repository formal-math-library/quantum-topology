import Canon.Lemmas.Links2.Proofs.SlicedTangle.FramedTangle
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Drawn

/-!
# Framed tangles with named components in space

A framed tangle diagram with named closed components (`FoamCat.FramedTangle`) draws a framed tangle
in the cube: ribbons without coupons, whose colours are the names of the components. Two diagrams
are related by the moves of framed isotopy exactly when the framed tangles that they draw can be
deformed into each other.

The framed tangles in the cube are those trivalent tangles that have no vertices. Every picture
draws one (`RefinedNotions.TrivalentIsotopy.exists_isDrawnBy`).

## Main definition

* `RefinedNotions.NamedTangles.picture`: a framed tangle diagram as a sliced picture without vertices.

## Main results

* `RefinedNotions.NamedTangles.isFramedIsotopic_iff_isotopic`: framed isotopy is isotopy of pictures.
* `RefinedNotions.NamedTangles.isFramedIsotopic_iff_isDeformableTo`: framed isotopy is isotopy of
  framed tangles in space.
-/

open Diagram.Layered Diagram.Layered.Piece Published3 FoamCat
open RefinedNotions.TrivalentIsotopy (Label Picture Vertex IsDrawnBy row)
open Published2.Links.LayeredIsotopy (Generated Framed)
open Published2.Links.SlicedTangle (tangleStep_iff isFramedIsotopic_iff equivalent_iff_generated
  framedTangleEquiv layerEquiv noCouponEquiv)

namespace RefinedNotions.NamedTangles

universe u v

variable {r : ℕ} {K : Type v} {bot top : K → List (TangleEnd Label)}

/-! ### Strands as coloured strands -/

/-- The colour of a strand: the strands of arcs have the colour `edge` and those of the closed
component number `i` the colour `loop i`. -/
def colour : TangleStrand r → TangleEnd Label
  | (none, b) => (.edge, b)
  | (some i, b) => (.loop i, b)

/-- The strand with a given colour. -/
def strand : TangleEnd Label → TangleStrand r
  | (.edge, b) => (none, b)
  | (.loop k, b) => (if h : k < r then some ⟨k, h⟩ else none, b)

/-- The colour of a strand determines the strand. -/
@[simp] theorem strand_colour (x : TangleStrand r) : strand (colour x) = x := by
  obtain ⟨_ | i, b⟩ := x <;> simp [strand, colour]

/-- The same strand run the other way has the other direction. -/
@[simp] theorem colour_reverse (x : TangleStrand r) : colour x.reverse = (colour x).flip := by
  obtain ⟨_ | i, b⟩ := x <;> rfl

/-- The other direction is that of the same strand run the other way. -/
@[simp] theorem strand_flip (x : TangleEnd Label) :
    (strand x.flip : TangleStrand r) = (strand x).reverse := by
  obtain ⟨_ | i, b⟩ := x <;> rfl

/-- A crossing, a cup or a cap of a framed tangle as an elementary tangle. -/
def elementaryTangle : Piece (TangleStrand r) PEmpty.{1} → ElementaryTangle Label K
  | .inl f => f.elim
  | .inr (.inl x) => cap (colour x)
  | .inr (.inr (.inl x)) => cup (colour x)
  | .inr (.inr (.inr (x, y, o))) => cross (colour x) (colour y) o

/-- A layer of a framed tangle as a simple tangle. -/
def simpleTangle (l : TangleLayer r) : SimpleTangle Label K :=
  (l.1.map colour, elementaryTangle l.2.1, l.2.2.map colour)

/-- An elementary tangle without coupon as a crossing, a cup or a cap of a framed tangle. -/
def piece : ElementaryTangle Label K → Option (Piece (TangleStrand r) PEmpty.{1})
  | .inl _ => none
  | .inr (.inl x) => some (cap (strand x))
  | .inr (.inr (.inl x)) => some (cup (strand x))
  | .inr (.inr (.inr (x, y, o))) => some (cross (strand x) (strand y) o)

/-- A simple tangle without coupon as a layer of a framed tangle. -/
def layer (l : SimpleTangle Label K) : Option (TangleLayer r) :=
  (piece l.2.1).map fun g => (l.1.map strand, g, l.2.2.map strand)

/-- The simple tangle of a layer determines the layer. -/
@[simp] theorem layer_simpleTangle (l : TangleLayer r) :
    layer (simpleTangle l : SimpleTangle Label K) = some l := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [layer, simpleTangle, elementaryTangle, piece, cap, cup, cross, Function.comp_def]

/-- The strands that enter an elementary tangle. -/
theorem dom_elementaryTangle (g : Piece (TangleStrand r) PEmpty.{1}) :
    dom TangleEnd.flip bot (elementaryTangle g) =
      (dom TangleStrand.reverse PEmpty.elim g).map colour := by
  obtain f | x | x | ⟨x, y, o⟩ := g
  · exact f.elim
  all_goals simp [elementaryTangle, dom, cap, cup, cross]

/-- The strands that leave an elementary tangle. -/
theorem cod_elementaryTangle (g : Piece (TangleStrand r) PEmpty.{1}) :
    cod TangleEnd.flip top (elementaryTangle g) =
      (cod TangleStrand.reverse PEmpty.elim g).map colour := by
  obtain f | x | x | ⟨x, y, o⟩ := g
  · exact f.elim
  all_goals simp [elementaryTangle, cod, cap, cup, cross]

/-- The moves of framed tangles are isotopy moves. -/
theorem isotopyMove_of_framed {M M' : List (TangleLayer r)}
    (h : Framed TangleStrand.reverse PEmpty.elim PEmpty.elim M M') :
    IsotopyMove bot top (M.map simpleTangle) (M'.map simpleTangle) := by
  rcases h with (⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, rfl, rfl⟩) |
    ⟨x, o, rfl, rfl⟩
  · exact .of_move (.inl ⟨elementaryTangle g, elementaryTangle h, m.map colour,
      by simp [simpleTangle, dom_elementaryTangle, cod_elementaryTangle],
      by simp [simpleTangle, dom_elementaryTangle, cod_elementaryTangle]⟩)
  · exact .of_move (.inr (.inl ⟨colour x, by simp [simpleTangle, elementaryTangle, cap, cup], rfl⟩))
  · exact .of_move (.inr (.inr (.inl ⟨colour x,
      by simp [simpleTangle, elementaryTangle, cap, cup], rfl⟩)))
  · exact .of_move (.inr (.inr (.inr (.inl ⟨colour z, colour x, o,
      by simp [simpleTangle, elementaryTangle, cap, cross],
      by simp [simpleTangle, elementaryTangle, cap, cross]⟩))))
  · exact .of_move (.inr (.inr (.inr (.inr (.inl ⟨colour z, colour x, o,
      by simp [simpleTangle, elementaryTangle, cup, cross],
      by simp [simpleTangle, elementaryTangle, cup, cross]⟩)))))
  · exact .of_move (.inr (.inr (.inr (.inr (.inr (.inl ⟨colour x, colour y, o,
      by simp [simpleTangle, elementaryTangle, cross], rfl⟩))))))
  · exact .of_move (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨colour x, colour y, colour z, o,
      by simp [simpleTangle, elementaryTangle, cross],
      by simp [simpleTangle, elementaryTangle, cross]⟩)))))))
  · exact f.elim
  · exact .inl (.inr ⟨colour x, o, by simp [simpleTangle, elementaryTangle, cap, cup, cross],
      by simp [simpleTangle, elementaryTangle, cap, cup, cross]⟩)

variable (bot top) in
/-- The strands that enter and that leave an elementary tangle without coupon. -/
theorem exists_piece (e : TangleEnd Label ⊕ TangleEnd Label ⊕ (TangleEnd Label × TangleEnd Label ×
    Bool)) : ∃ g : Piece (TangleStrand r) PEmpty.{1},
      piece (.inr e : ElementaryTangle Label K) = some g ∧
      dom TangleStrand.reverse PEmpty.elim g = (dom TangleEnd.flip bot (.inr e)).map strand ∧
      cod TangleStrand.reverse PEmpty.elim g = (cod TangleEnd.flip top (.inr e)).map strand := by
  obtain x | x | ⟨x, y, o⟩ := e <;>
    exact ⟨_, rfl, by simp [dom, cap, cup, cross], by simp [cod, cap, cup, cross]⟩

/-- The isotopy moves without coupons are moves of framed tangles. -/
theorem framed_of_isotopyMove {M M' : List (SimpleTangle Label K)}
    (h : IsotopyMove bot top M M') (hM : couponsOf M = []) :
    Framed TangleStrand.reverse PEmpty.elim PEmpty.elim (M.filterMap layer)
      (M'.filterMap layer : List (TangleLayer r)) := by
  rcases h with (⟨h, -⟩ | ⟨x, o, rfl, rfl⟩) | ⟨z, k, o, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, k, o, rfl, rfl⟩
    · rcases g with k | g
      · cases hM
      rcases h with k | h
      · cases hM
      obtain ⟨g', hg, hgd, hgc⟩ := exists_piece (r := r) bot top g
      obtain ⟨h', hh, hhd, hhc⟩ := exists_piece (r := r) bot top h
      exact .inl (.inl ⟨g', h', m.map strand, by simp [layer, hg, hh, hgc, hhd],
        by simp [layer, hg, hh, hgd, hhc]⟩)
    · exact .inl (.inr (.inl ⟨strand x, by simp [layer, piece, cap, cup], rfl⟩))
    · exact .inl (.inr (.inr (.inl ⟨strand x, by simp [layer, piece, cap, cup], rfl⟩)))
    · exact .inl (.inr (.inr (.inr (.inl ⟨strand z, strand x, o,
        by simp [layer, piece, cap, cross], by simp [layer, piece, cap, cross]⟩))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨strand z, strand x, o,
        by simp [layer, piece, cup, cross], by simp [layer, piece, cup, cross]⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨strand x, strand y, o,
        by simp [layer, piece, cross], rfl⟩))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨strand x, strand y, strand z, o,
        by simp [layer, piece, cross], by simp [layer, piece, cross]⟩)))))))
    · cases hM
  · exact .inr ⟨strand x, o, by simp [layer, piece, cap, cup, cross],
      by simp [layer, piece, cap, cup, cross]⟩
  · cases hM
  · simp [couponTurnedLeft, couponsOf, node] at hM

/-! ### Framed tangles as pictures -/

/-- The layers of a framed tangle are a sliced diagram. -/
theorem isPath_map_simpleTangle {s t : List (TangleStrand r)} {A : List (TangleLayer r)}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim s A t) :
    IsPath TangleEnd.flip bot top (s.map colour) (A.map simpleTangle) (t.map colour) := by
  induction A generalizing s with
  | nil => exact congrArg _ h
  | cons l A ih =>
    refine ⟨?_, ?_⟩
    · simp [h.1, Layer.dom, simpleTangle, dom_elementaryTangle]
    · have e : Layer.cod TangleEnd.flip top (simpleTangle l) =
          (l.cod TangleStrand.reverse PEmpty.elim).map colour := by
        simp [Layer.cod, simpleTangle, cod_elementaryTangle]
      rw [e]
      exact ih h.2

/-- A sliced diagram without coupons gives layers of a framed tangle. -/
theorem isPath_filterMap_layer {s t : List (TangleEnd Label)} {A : List (SimpleTangle Label K)}
    (h : IsPath TangleEnd.flip bot top s A t) (hA : couponsOf A = []) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (s.map strand)
      (A.filterMap layer : List (TangleLayer r)) (t.map strand) := by
  induction A generalizing s with
  | nil => exact congrArg _ h
  | cons l A ih =>
    obtain ⟨p, k | e, q⟩ := l
    · cases hA
    obtain ⟨g, hg, hd, hc⟩ := exists_piece (r := r) bot top e
    rw [List.filterMap_cons_some (b := (p.map strand, g, q.map strand)) (by simp [layer, hg])]
    refine ⟨by simp [h.1, Layer.dom, hd], ?_⟩
    have e' : Layer.cod TangleStrand.reverse PEmpty.elim (p.map strand, g, q.map strand) =
        (Layer.cod TangleEnd.flip top (p, .inr e, q)).map strand := by
      simp [Layer.cod, hc]
    rw [e']
    exact ih h.2 hA

/-- Straight strands on both sides of simple tangles without coupon. -/
theorem filterMap_layer_whisker (p q : List (TangleEnd Label)) (A : List (SimpleTangle Label K)) :
    ((A.map (Layer.whisker p q)).filterMap layer : List (TangleLayer r)) =
      (A.filterMap layer).map (Layer.whisker (p.map strand) (q.map strand)) := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun l _ => ?_
  simp [layer, Layer.whisker, Function.comp_def]

/-- Isotopic sliced diagrams without coupons are isotopic as framed tangles. -/
theorem generated_of_isotopic {s t : List (TangleEnd Label)} {w w' : SlicedTangle bot top s t}
    (h : w.Isotopic w') : (couponsOf w.1 = [] ↔ couponsOf w'.1 = []) ∧ (couponsOf w.1 = [] →
      Generated TangleStrand.reverse PEmpty.elim PEmpty.elim
        (Framed TangleStrand.reverse PEmpty.elim PEmpty.elim) (s.map strand) (t.map strand)
        (w.1.filterMap layer) (w'.1.filterMap layer : List (TangleLayer r))) := by
  induction h with
  | refl w => exact ⟨.rfl, fun hw => .refl (isPath_filterMap_layer w.2 hw)⟩
  | symm w w' _ ih => exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.2 hw)).symm⟩
  | trans w w' w'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hw => (ih.2 hw).trans (ih'.2 (ih.1.1 hw))⟩
  | rel w w' h =>
    obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
    have hM : couponsOf M = [] ↔ couponsOf M' = [] := by
      rw [← List.length_eq_zero_iff, h.couponsOf_perm.length_eq, List.length_eq_zero_iff]
    have hp : couponsOf w.1 = [] ↔ couponsOf w'.1 = [] := by simp [e, e', hM]
    refine ⟨hp, fun hw => .of_replaces ⟨B.filterMap layer, C.filterMap layer, M.filterMap layer,
      M'.filterMap layer, p.map strand, q.map strand, framed_of_isotopyMove h ?_, ?_, ?_⟩
      (isPath_filterMap_layer w.2 hw) (isPath_filterMap_layer w'.2 (hp.1 hw))⟩
    · simp_all
    · rw [e, List.filterMap_append, List.filterMap_append, filterMap_layer_whisker]
    · rw [e', List.filterMap_append, List.filterMap_append, filterMap_layer_whisker]

/-! ### Framed tangles in the cube -/

/-- The ends of a framed tangle: they belong to arcs. -/
def ends (u : List Bool) : List (TangleEnd Label) :=
  u.map fun b => (.edge, b)

variable {u v : List Bool}

/-- A framed tangle as a sliced picture without vertices. -/
def picture (T : FramedTangle r u v) : Picture (ends u) (ends v) :=
  ⟨T.layers.map simpleTangle, by
    simpa [ends, colour, Function.comp_def] using isPath_map_simpleTangle T.isPath⟩

/-- The picture of a framed tangle has no vertices. -/
theorem couponsOf_picture (T : FramedTangle r u v) : couponsOf (picture T).1 = [] := by
  refine List.filterMap_eq_nil_iff.2 fun l hl => ?_
  obtain ⟨⟨p, f | x | x | ⟨x, y, o⟩, q⟩, -, rfl⟩ := List.mem_map.1 hl
  · exact f.elim
  all_goals rfl

/-- **Framed isotopy of framed tangles is isotopy of their pictures.** -/
theorem isFramedIsotopic_iff_isotopic {T T' : FramedTangle r u v} :
    T.IsFramedIsotopic T' ↔ (picture T).Isotopic (picture T') := by
  constructor
  · intro h
    induction h with
    | rel T T' h =>
      obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := tangleStep_iff.1 h
      have hw (M : List (TangleLayer r)) : (M.map (Layer.whisker p q)).map simpleTangle =
          (M.map simpleTangle : List (SimpleTangle Label Vertex)).map
            (Layer.whisker (p.map colour) (q.map colour)) := by
        simp [simpleTangle, Layer.whisker]
      exact .rel _ _ ⟨B.map simpleTangle, C.map simpleTangle, _, _, p.map colour, q.map colour,
        isotopyMove_of_framed h,
        (congrArg (List.map simpleTangle) e).trans (by rw [List.map_append, List.map_append, hw]),
        (congrArg (List.map simpleTangle) e').trans (by rw [List.map_append, List.map_append, hw])⟩
    | refl T => exact Relation.EqvGen.refl _
    | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  · intro h
    have := (generated_of_isotopic (r := r) h).2 (couponsOf_picture T)
    have hl (T : FramedTangle r u v) : (picture T).1.filterMap layer = T.layers := by
      simp [picture, List.filterMap_map]
    have he (u : List Bool) : (ends u).map strand =
        u.map fun b => ((none, b) : TangleStrand r) := by
      simp [ends, strand, Function.comp_def]
    have hs (T : FramedTangle r u v) : (framedTangleEquiv u v T).1.slices.map
        (layerEquiv (.refl _) (noCouponEquiv _)) = T.layers :=
      congrArg FramedTangle.layers ((framedTangleEquiv u v).symm_apply_apply T)
    rw [isFramedIsotopic_iff, equivalent_iff_generated, hs, hs]
    rwa [hl, hl, he, he] at this

/-- **Framed isotopy by moves is isotopy in space.** Two framed tangle diagrams with named closed
components are framed isotopic exactly when the framed tangles that they draw in the cube can be
deformed into each other, with the names of their components. -/
theorem isFramedIsotopic_iff_isDeformableTo {T T' : FramedTangle r u v}
    {D D' : RibbonGraphB.Diagram (RibbonDiagramB.boundary (row (ends u)))
      (RibbonDiagramB.boundary (row (ends v)))}
    (h : IsDrawnBy D (picture T)) (h' : IsDrawnBy D' (picture T')) :
    T.IsFramedIsotopic T' ↔ D.IsDeformableTo D' :=
  isFramedIsotopic_iff_isotopic.trans (h.isDeformableTo_iff h').symm

end RefinedNotions.NamedTangles
