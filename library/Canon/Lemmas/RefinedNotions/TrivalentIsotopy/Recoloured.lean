/-
Trivalent tangles in the cube with new names.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Parts
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Renaming
import Canon.Lemmas.FurtherNotions.KirbyPlug.ValueMap

/-!
# Trivalent tangles in the cube with new names

The numbers of the vertices and the colours of the closed components are changed in a ribbon graph
in the cube. It is drawn by the picture with the same changes.

## Main definitions and result

* `RefinedNotions.TrivalentIsotopy.Renaming.diagram`: a ribbon graph in the cube with new names.
* `RefinedNotions.TrivalentIsotopy.Renaming.picture`: a picture with new names.
* `RefinedNotions.TrivalentIsotopy.IsDrawnBy.parts`: the vertices and the colours of a tangle and of
  its pictures, and the picture of a tangle with new names.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram RibbonDiagramB Set
open Published3 Diagram.Layered LatticeConjectures.Skein

namespace RefinedNotions.TrivalentIsotopy

/-- The colours of the points of a row are those of its ends. -/
theorem exists_mem_ends {X : FreeMonoidalCategory (Label × Bool)}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × Label × Bool} (ha : a ∈ (boundary X).pts) :
    ∃ b ∈ ends X, b.1 = a.2.2.1 := by
  induction X generalizing a with
  | of b => exact ⟨b, List.mem_singleton_self b, by rw [show a = _ from ha]⟩
  | unit => exact ha.elim
  | tensor X Y ihX ihY =>
    obtain ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ := ha
    · exact (ihX ha).imp fun b hb => ⟨List.mem_append_left _ hb.1, hb.2⟩
    · exact (ihY ha).imp fun b hb => ⟨List.mem_append_right _ hb.1, hb.2⟩

/-- The points of a row of edges have the colour `edge`. -/
theorem eq_edge_of_mem_pts {t : List (TangleEnd Label)} (ht : ∀ a ∈ t, a.1 = .edge)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × Label × Bool} (ha : a ∈ (boundary (row t)).pts) : a.2.2.1 = .edge := by
  obtain ⟨b, hb, e⟩ := exists_mem_ends ha
  exact e.symm.trans (ht b (GraphSlices.ends_row t ▸ hb))

namespace Renaming

variable (ρ : Renaming) {s t : List (TangleEnd Label)}

theorem pts_row (hs : ∀ a ∈ s, a.1 = .edge) :
    (boundary (row s)).pts = mapPt ρ.functor '' (boundary (row s)).pts := by
  refine ((image_congr fun a ha => ?_).trans (image_id _)).symm
  obtain ⟨x, y, c, b⟩ := a
  obtain rfl : c = .edge := eq_edge_of_mem_pts hs ha
  rfl

/-- A ribbon graph in the cube whose ends have the colour `edge`, with new names. -/
noncomputable def diagram (hs : ∀ a ∈ s, a.1 = .edge) (ht : ∀ a ∈ t, a.1 = .edge)
    (D : Diagram (boundary (row s)) (boundary (row t))) :
    Diagram (boundary (row s)) (boundary (row t)) :=
  mapColours ρ.isStrictOnObjects (ρ.pts_row hs) (ρ.pts_row ht) D

theorem isPath_layer {w : List (SimpleTangle Label Vertex)}
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t) :
    IsPath TangleEnd.flip Vertex.bot Vertex.top (s.map ρ.strand) (w.map ρ.layer)
      (t.map ρ.strand) := by
  induction w generalizing s with
  | nil => exact congrArg (List.map ρ.strand) h
  | cons l w ih =>
    refine ⟨?_, ?_⟩
    · rw [h.1]
      simp [Layer.dom, layer, dom_piece]
    · convert ih h.2 using 1
      simp [Layer.cod, layer, cod_piece]

/-- A picture whose ends have the colour `edge`, with new names. -/
def picture (hs : ∀ a ∈ s, a.1 = .edge) (ht : ∀ a ∈ t, a.1 = .edge) (w : Picture s t) :
    Picture s t :=
  ⟨w.1.map ρ.layer, by
    have h := ρ.isPath_layer w.2
    rwa [ρ.map_strand hs, ρ.map_strand ht] at h⟩

variable (hs : ∀ a ∈ s, a.1 = .edge) (ht : ∀ a ∈ t, a.1 = .edge)

include hs in
theorem mapRow_row : DGGPR.mapRow ρ.label (row s) = row s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨_, b⟩ := a
    cases hs _ List.mem_cons_self
    exact congrArg (FreeMonoidalCategory.tensor (.of (.edge, b)))
      (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))

/-- **A picture draws a tangle in the cube that is also drawn with new names.**  The tangle has the
vertices of the picture and, among others, the colours of its maxima. -/
theorem exists_isDrawnBy (w : Picture s t) :
    ∃ D : Diagram (boundary (row s)) (boundary (row t)),
      (∀ ρ : Renaming, IsDrawnBy (ρ.diagram hs ht D) (ρ.picture hs ht w)) ∧
        range D.couponRow = {x | ∃ v ∈ couponsOf w.1, x = v.couponRow} ∧
          ∀ l ∈ w.1, ∀ a, l.2.1 = .inr (.inl a) → a.1 ∈ range D.colouring.ribbon := by
  obtain ⟨S, hS, hrow, hcol⟩ := exists_reads w.2 (GraphSlices.ends_row s) (GraphSlices.ends_row t)
  let S' : RibbonDiagramB Label (row s) (row t) :=
    (RibbonDiagramB.struct (𝟙 (row s))).comp (S.comp (.struct (𝟙 (row t))))
  obtain ⟨E, hE⟩ := S'.isDrawn
  refine ⟨E, fun ρ => ?_, ?_, ?_⟩
  · let a : row s ⟶ DGGPR.mapRow ρ.label (row s) := eqToHom (ρ.mapRow_row hs).symm
    let b : DGGPR.mapRow ρ.label (row t) ⟶ row t := eqToHom (ρ.mapRow_row ht)
    have h₁ : Row.IsRebracketing (Row.ofStruct (C := Label) a) := ⟨a, rfl⟩
    have h₂ : Row.IsRebracketing (Row.ofStruct (C := Label) b) := ⟨b, rfl⟩
    refine ⟨(RibbonDiagramB.struct a).comp ((ρ.graph S).comp (.struct b)), ρ.diagram hs ht E,
      isSliced_of_reads ((((hS ρ).copy (ρ.map_strand hs) rfl (ρ.map_strand ht)).of_comp_right
        (Row.ofStruct b)).of_comp_left (Row.ofStruct a)), ?_, .refl _⟩
    rw [diagram, figure_mapColours, hE]
    exact (DGGPR.recolour_comp (DGGPR.recolour_struct_of_eq (ρ.mapRow_row hs).symm rfl a
      (𝟙 (row s))) (DGGPR.recolour_comp (ρ.figure_graph S)
        (DGGPR.recolour_struct_of_eq rfl (ρ.mapRow_row ht).symm b (𝟙 (row t))))).symm
  · rw [← hrow]
    refine (range_subset_iff.2 fun c => ?_).antisymm fun x hx =>
      exists_couponRow_eq_of_mem_couponRows S' hE (.inr (.inl hx))
    obtain hc | hc | hc := couponRow_mem_couponRows S' hE c
    exacts [hc.elim, hc, hc.elim]
  · intro l hl a ha
    rw [← colours_figure_eq_range, hE]
    exact strandColours_subset_colours_figure S' (.inr (.inl (hcol l hl a ha)))

theorem strand_eq_id {ρ : Renaming} (hρ : ρ.loop = .loop) : ρ.strand = _root_.id := by
  refine funext fun ⟨c, b⟩ => ?_
  cases c
  · rfl
  · exact Prod.ext (congrFun hρ _) rfl

/-- The change that changes no name. -/
def same : Renaming :=
  ⟨.loop, _root_.id⟩

theorem layer_same (l : SimpleTangle Label Vertex) : same.layer l = l := by
  have h : same.strand = _root_.id := strand_eq_id rfl
  obtain ⟨A, v | a | a | ⟨a, b, o⟩, B⟩ := l <;> simp only [layer, piece, h, List.map_id] <;> rfl

theorem figure_diagram_same (D : Diagram (boundary (row s)) (boundary (row t))) :
    (same.diagram hs ht D).figure = D.figure := by
  have h (c : Label) : same.label c = c := by cases c <;> rfl
  refine (figure_mapColours _ _ _ _).trans (Prod.ext ?_ ?_)
  · refine Eq.trans (image_congr fun z _ => ?_) (image_id _)
    exact congrArg (fun c => (z.1, z.2.1, z.2.2.1, c)) (h _)
  · refine Eq.trans (image_congr fun z _ => ?_) (image_id _)
    exact Prod.ext rfl (Label.arrow_ext (h _) (h _) (Multiset.map_id _))

end Renaming

variable {s t : List (TangleEnd Label)} {D : Diagram (boundary (row s)) (boundary (row t))}
  {w : Picture s t}

/-- A tangle that can be deformed into a tangle is drawn by the pictures of the latter. -/
theorem IsDrawnBy.of_isDeformableTo {E : Diagram (boundary (row s)) (boundary (row t))}
    (h : IsDrawnBy E w) (hD : D.IsDeformableTo E) : IsDrawnBy D w := by
  obtain ⟨T, F, hT, hF, hEF⟩ := h
  exact ⟨T, F, hT, hF, hD.trans hEF⟩

/-- **The vertices of a tangle are those of its pictures**, the colours of the maxima of a picture
are colours of the tangle, and the tangle is drawn with new names by the picture with new names. -/
theorem IsDrawnBy.parts (hs : ∀ a ∈ s, a.1 = .edge) (ht : ∀ a ∈ t, a.1 = .edge)
    (h : IsDrawnBy D w) :
    range D.couponRow = {x | ∃ v ∈ couponsOf w.1, x = v.couponRow} ∧
      (∀ l ∈ w.1, ∀ a, l.2.1 = .inr (.inl a) → a.1 ∈ range D.colouring.ribbon) ∧
        ∀ ρ : Renaming, IsDrawnBy (ρ.diagram hs ht D) (ρ.picture hs ht w) := by
  obtain ⟨E, hE, hrow, hcol⟩ := Renaming.exists_isDrawnBy hs ht w
  have hw : Renaming.same.picture hs ht w = w := Subtype.ext
    ((List.map_congr_left fun l _ => Renaming.layer_same l).trans (List.map_id _))
  have hD : D.IsDeformableTo E := ((h.isDeformableTo_iff (hE .same)).2 (hw.symm ▸ .refl _)).trans
    (isDeformableTo_of_figure_eq (Renaming.figure_diagram_same hs ht E))
  refine ⟨hD.range_couponRow.trans hrow, fun l hl a ha => ?_, fun ρ => (hE ρ).of_isDeformableTo
    (FurtherNotions.KirbyPlug.isDeformableTo_mapColours _ _ _ hD)⟩
  obtain ⟨e, -, he, -⟩ := exists_equiv_of_isDeformableTo hD
  obtain ⟨r, hr⟩ := hcol l hl a ha
  exact ⟨e.symm r, by rw [← hr, ← (he _).1, e.apply_symm_apply]⟩

end RefinedNotions.TrivalentIsotopy
