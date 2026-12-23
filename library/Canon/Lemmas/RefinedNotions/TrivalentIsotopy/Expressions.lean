/-
Pictures of expressions in elementary ribbon graphs.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.InCube

/-!
# Pictures of expressions

An expression in elementary ribbon graphs all of whose coupons are vertices has a sliced picture.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_reads`: a picture that is read as the expression.
* `RefinedNotions.TrivalentIsotopy.isSliced_of_reads`: such a picture is a sliced diagram of the
  expression.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB Published3 Diagram.Layered

namespace RefinedNotions.TrivalentIsotopy

/-- A vertex as a ribbon graph. -/
def vertexGraph (v : Vertex) :
    GraphReading.row _root_.id v.bot ⟶ GraphReading.row (C := Label) _root_.id v.top :=
  GraphSlices.couponHom v.coupon

/-! ### The colours of coupons -/

/-- An isomorphism between colours of ribbons is empty. -/
theorem Label.hom_eq_zero {V W : Label} (e : V ≅ W) : e.hom = (0 : Multiset (ℕ × Bool)) :=
  (add_eq_zero (α := Multiset (ℕ × Bool)).1 e.hom_inv_id).1

/-- Isomorphisms do not change the colour of a coupon. -/
theorem Label.hom_comp_comp_hom {V V' W W' : Label} (e : V' ≅ V) (f : V ⟶ W) (e' : W ≅ W') :
    e.hom ≫ f ≫ e'.hom = (f : Multiset (ℕ × Bool)) := by
  rw [hom_eq_zero e, hom_eq_zero e']
  exact (zero_add (M := Multiset (ℕ × Bool)) _).trans (add_zero (M := Multiset (ℕ × Bool)) _)

/-- A coupon is known from its rows of ends and from its colour, up to the brackets of the rows. -/
theorem agree_coupon {X Y X' Y' : FreeMonoidalCategory (Label × Bool)} {f : obj X ⟶ obj Y}
    {f' : obj X' ⟶ obj Y'} (hX : ends X' = ends X) (hY : ends Y = ends Y')
    (h : (f : Multiset (ℕ × Bool)) = f') :
    Row.Agree (Row.mk (.coupon X Y f)) (Row.mk (.coupon X' Y' f')) := by
  let s := (nonempty_hom_of_ends_eq hX).some
  let s' := (nonempty_hom_of_ends_eq hY).some
  have h₁ : Row.IsRebracketing (Row.ofStruct (C := Label) s) := ⟨s, rfl⟩
  have h₂ : Row.IsRebracketing (Row.ofStruct (C := Label) s') := ⟨s', rfl⟩
  have hf : rowMap s ≫ f ≫ rowMap s' = f' :=
    (Label.hom_comp_comp_hom (asIso (rowMap s)) f (asIso (rowMap s'))).trans h
  have h : Row.ofStruct s ≫ Row.mk (.coupon X Y f) ≫ Row.ofStruct s' =
      Row.mk (.coupon X' Y' f') :=
    (Row.sound (IsotopicB.coupon_struct s f s')).trans
      (congrArg (fun f => Row.mk (.coupon _ _ f)) hf)
  rw [← h]
  exact ((Row.Agree.of_comp_left (ha := h₁) _ _).trans (.of_comp_right (hb := h₂) _ _)).symm

/-! ### Pictures -/

/-- The row of ends of a bracketed row of signed colours. -/
abbrev endsRow (X : FreeMonoidalCategory (Label × Bool)) : RibbonGraphCat Vertex.bot Vertex.top :=
  ⟨ends X⟩

/-- The entries of a bracketed row, when the colours are kept. -/
theorem ends_eq_map (X : FreeMonoidalCategory (Label × Bool)) :
    ends X = (endsRow X).ends.map (Prod.map _root_.id _root_.id) :=
  (List.map_id _).symm

/-- Vertical strands are read as vertical strands. -/
theorem readsHom_id (X : Row Label) :
    GraphReading.ReadsHom vertexGraph (𝟙 (endsRow X)) (𝟙 X) :=
  .strands (X := endsRow X) rfl (𝟙 X) (ends_eq_map X)

attribute [local instance] GraphReading.pairing in
/-- An expression all of whose coupons are vertices is the reading of a sliced ribbon graph. -/
theorem exists_readsHom {X Y : FreeMonoidalCategory (Label × Bool)} (T : RibbonDiagramB Label X Y)
    (hT : ∀ x ∈ couponRows T, ∃ v : Vertex, x = v.couponRow) :
    ∃ f : endsRow X ⟶ endsRow Y, GraphReading.ReadsHom vertexGraph f (Row.mk T) := by
  induction T with
  | id X => exact ⟨_, readsHom_id X⟩
  | comp f g ihf ihg =>
    obtain ⟨a, ha⟩ := ihf fun x hx => hT x (.inl hx)
    obtain ⟨b, hb⟩ := ihg fun x hx => hT x (.inr hx)
    exact ⟨a ≫ b, ha.comp hb⟩
  | tensor f g ihf ihg =>
    obtain ⟨a, ha⟩ := ihf fun x hx => hT x (.inl hx)
    obtain ⟨b, hb⟩ := ihg fun x hx => hT x (.inr hx)
    exact ⟨a ⊗ₘ b, ha.tensor hb⟩
  | @struct X Y s =>
    have : Row.IsRebracketing (Row.ofStruct s) := ⟨s, rfl⟩
    exact ⟨(RibbonGraphCat.strands (ends_eq_of_hom s)).hom,
      .strands (ends_eq_of_hom s) (Row.ofStruct s) (ends_eq_map X)⟩
  | crossing X Y =>
    exact ⟨(β_ (endsRow X) (endsRow Y)).hom, .braiding_hom (ends_eq_map X) (ends_eq_map Y)⟩
  | crossingInv X Y =>
    exact ⟨(β_ (endsRow X) (endsRow Y)).inv, .braiding_inv (ends_eq_map X) (ends_eq_map Y)⟩
  | twist X => exact ⟨_, .twistHom (ends_eq_map X)⟩
  | twistInv X =>
    have h : GraphReading.ReadsHom vertexGraph ((RibbonGraphCat.twist _ _).hom.app (endsRow X))
        (Row.twist.hom.app X) := by
      rw [RibbonGraphCat.twist_hom_app]
      exact .twistHom (ends_eq_map X)
    exact ⟨_, h.inv (Iso.hom_inv_id_app _ _) (Iso.inv_hom_id_app Row.twist (X : Row Label))⟩
  | cup V =>
    let f : endsRow .unit ⟶ endsRow ((FreeMonoidalCategory.of (V, true)).tensor
      (FreeMonoidalCategory.of (V, false))) :=
      RibbonGraphCat.homMk (SlicedTangle.ofElementary (.cup (V, true)))
    exact ⟨f, .homMk (GraphReading.Reads.cup (V, true))⟩
  | cap V =>
    let f : endsRow ((FreeMonoidalCategory.of (V, false)).tensor
      (FreeMonoidalCategory.of (V, true))) ⟶ endsRow .unit :=
      RibbonGraphCat.homMk (SlicedTangle.ofElementary (.cap (V, true)))
    exact ⟨f, .homMk (GraphReading.Reads.cap (V, true))⟩
  | coupon X Y f =>
    obtain ⟨v, hv⟩ := hT _ rfl
    have h := (GraphReading.Reads.node (G := vertexGraph) v).agree (agree_coupon
      (congrArg Prod.fst hv).symm (congrArg (fun x => x.2.1) hv)
        ((Label.hom_comp_comp_hom (rowIso X) f (rowIso Y).symm).symm.trans
          (congrArg (fun x => (x.2.2.hom : Multiset (ℕ × Bool))) hv)))
    have h := h.copy (congrArg Prod.fst hv).symm rfl (congrArg (fun x => x.2.1) hv).symm
    let f : endsRow X ⟶ endsRow Y := RibbonGraphCat.homMk ⟨_, h.choose⟩
    exact ⟨f, .homMk h⟩

/-- An expression all of whose coupons are vertices is the reading of a picture. -/
theorem exists_reads {s t : List (TangleEnd Label)} {T : RibbonDiagramB Label (row s) (row t)}
    (hT : ∀ x ∈ couponRows T, ∃ v : Vertex, x = v.couponRow) :
    ∃ w : Picture s t, GraphReading.Reads vertexGraph s w.1 t (Row.mk T) := by
  obtain ⟨f, hf⟩ := exists_readsHom T hT
  obtain ⟨w, rfl⟩ := RibbonGraphCat.homMk_surjective f
  have h := hf.reads.copy (GraphSlices.ends_row s) rfl (GraphSlices.ends_row t)
  exact ⟨⟨w.1, h.choose⟩, h⟩

/-- A word of simple tangles with the vertices as coupons has the same reading. -/
theorem reads_mapCoupons {s t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t) :
    GraphReading.Reads GraphSlices.couponHom s (mapCoupons Vertex.coupon w) t
      (GraphReading.wordHom _root_.id vertexGraph w h) := by
  induction w generalizing s with
  | nil =>
    exact (GraphReading.Reads.nil (G := GraphSlices.couponHom)
      (GraphReading.wordHom _root_.id vertexGraph [] h) (GraphReading.ends_row _root_.id s)).copy
        rfl rfl h
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    have hg : GraphReading.Reads GraphSlices.couponHom (ElementaryTangle.bottom Vertex.bot g)
        [([], g.map Vertex.coupon _root_.id, [])] (ElementaryTangle.top Vertex.top g)
          (GraphReading.pieceHom _root_.id vertexGraph g) := by
      obtain v | a | a | ⟨a, b, o⟩ := g
      · exact .node v.coupon
      · exact .cap a
      · exact .cup a
      · exact .cross a b o
    have h₁ := (ih h.2).of_comp_left (Row.rebracket (C := Label)
      (GraphReading.ends_whisker _root_.id p q (GraphReading.ends_pieceTop _root_.id g)))
    have h₂ := ((hg.whisker p q rfl rfl).comp h₁).of_comp_left (Row.rebracket (C := Label)
      ((congrArg (fun r => ends (GraphReading.row _root_.id r)) h.1).trans
        (GraphReading.ends_whisker _root_.id p q (GraphReading.ends_pieceBot _root_.id g)).symm))
    exact h₂.copy h.1.symm (by simp [mapCoupons, Layer.whisker]) rfl

/-- A picture that is read as an expression is a sliced diagram of the expression. -/
theorem isSliced_of_reads {s t : List (TangleEnd Label)} {w : List (SimpleTangle Label Vertex)}
    {T : RibbonDiagramB Label (row s) (row t)}
    (h : GraphReading.Reads vertexGraph s w t (Row.mk T)) :
    GraphSlices.IsSliced (mapCoupons Vertex.coupon w) T := by
  obtain ⟨hw, h⟩ := h
  have h := ((reads_mapCoupons hw).agree h).copy (GraphSlices.ends_row s).symm rfl
    (GraphSlices.ends_row t).symm
  obtain ⟨T', hp, e⟩ := GraphSlices.exists_isSliced _ h.choose
  have h' := GraphSlices.readsHom_slice T'
  rw [e] at h'
  exact ⟨hp, (GraphSlices.slice_eq_of_isotopic (Row.isotopic (h.eq h'.reads))).trans e⟩

end RefinedNotions.TrivalentIsotopy
