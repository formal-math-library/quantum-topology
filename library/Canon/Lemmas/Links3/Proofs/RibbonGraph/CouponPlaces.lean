import Canon.Lemmas.FurtherNotions.Proofs.RibbonPresentation

/-!
# The places at which ribbons are attached to coupons

Isotopies that move space and carry the squares of coupons along point by point keep the places
of the squares at which ribbons are attached.  Deformations through ribbon graphs may slide the
ribbons along the bases of the coupons.  So there are ribbon graphs that can be deformed into each
other and that are not related by such motions of space: a ribbon that runs straight up to the
middle of the lower base of a coupon, and one that is attached to a place on the left of the middle.

The relation `Diagram.Isomorphic` forgets the parameters of the coupons.  The motions of space that
keep them lie in the wider relation `Published3.Links.CouponPlaces.PointwiseIsomorphic`, and even
this one does not relate the two graphs.

## Main results

* `Published3.Links.CouponPlaces.attachments_eq_of_isomorphic`: the places are kept.
* `Published3.Links.CouponPlaces.exists_isDeformableTo_not_isomorphic`: the example.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB FurtherNotions

universe v u

noncomputable section

namespace Published3.Links.CouponPlaces

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Two diagrams are related by finitely many continuous families of injective maps of a diagram
into space that carry the squares of the coupons along point by point.  The maps are defined on the
diagram only and need not extend to space.  So this relation contains the one by motions of space
and is wider, since a knotted piece of a ribbon may be pulled tight; it serves to tell diagrams
apart. -/
abbrev PointwiseIsomorphic {A B : Boundary V} (D D' : Diagram A B) : Prop :=
  Relation.EqvGen (fun E E' : Diagram A B => ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ E.support) ∧
    (∀ x ∈ E.support, H 0 x = x) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) E.support) ∧
    E'.figure = E.figure.map (H 1)) D D'

/-- The places of the squares of the coupons of a figure that are points of ribbons. -/
def attachments (F : Figure V) : Set unitSquare :=
  {q | ∃ w ∈ F.2, ∃ z ∈ F.1, w.1 q = z.1}

/-- A map of space that is injective on a diagram keeps the places of attachment. -/
theorem attachments_map {A B : Boundary V} {D : Diagram A B} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn h D.support) : attachments (D.figure.map h) = attachments D.figure := by
  ext q
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨z, hz, rfl⟩, e⟩
    refine ⟨w, hw, z, hz, hinj ?_ ?_ e⟩
    · obtain ⟨c, rfl⟩ := hw
      exact Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩)
    · obtain ⟨r, s, hs, -, -, -, -, -, rfl⟩ := hz
      exact Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)
  · rintro ⟨w, hw, z, hz, e⟩
    exact ⟨_, mem_image_of_mem _ hw, _, mem_image_of_mem _ hz, congrArg h e⟩

/-- **Motions of space keep the places at which ribbons are attached to coupons**, if they carry the
squares of the coupons along point by point. -/
theorem attachments_eq_of_isomorphic {A B : Boundary V} {D D' : Diagram A B}
    (h : PointwiseIsomorphic D D') : attachments D.figure = attachments D'.figure := by
  induction h with
  | rel D D' h =>
    obtain ⟨H, -, -, hinj, h⟩ := h
    rw [h, attachments_map (hinj 1 (right_mem_Icc.2 zero_le_one))]
  | refl D => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The row with one upward end, coloured by the unit object. -/
abbrev oneEnd : FreeMonoidalCategory (V × Bool) := .of (𝟙_ V, true)

/-- The row without ends. -/
abbrev noEnd : FreeMonoidalCategory (V × Bool) := .unit

/-- The row with one end and an empty row on its right. -/
abbrev wideEnd : FreeMonoidalCategory (V × Bool) := oneEnd.tensor noEnd

/-- The rebracketing that adds the empty row. -/
abbrev widen : oneEnd (V := V) ⟶ wideEnd := (ρ_ oneEnd).inv

variable (f : obj (wideEnd (V := V)) ⟶ obj (noEnd (V := V)))

/-- A coupon with one ribbon below it, attached on the left of the middle of its base. -/
abbrev slanted : RibbonDiagramB V oneEnd noEnd :=
  (RibbonDiagramB.struct widen).comp
    ((RibbonDiagramB.coupon wideEnd noEnd f).comp (RibbonDiagramB.struct (𝟙 noEnd)))

/-- The same coupon with a straight ribbon below it. -/
abbrev straight : RibbonDiagramB V oneEnd noEnd :=
  .coupon oneEnd noEnd ((FreeMonoidalCategory.project signedObj).map widen ≫ f ≫
    (FreeMonoidalCategory.project signedObj).map (𝟙 noEnd))

/-- The middle of the lower base of a coupon. -/
def middle : unitSquare := ⟨(1 / 2, 0), by norm_num [unitSquare]⟩

/-- The figure of a coupon with one ribbon below it. -/
theorem figure_coupon_noEnd (X : FreeMonoidalCategory (V × Bool)) (m : Block) (a : V × Bool)
    (hm : places X = [m]) (ha : ends X = [a]) (f : obj X ⟶ obj (noEnd (V := V))) :
    (RibbonDiagramB.coupon X noEnd f).figure = ((legFigure false m a).1,
      {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso noEnd).inv))}) := by
  have h₁ : (⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2) = legFigure false m a := by
    simp only [hm, ha, List.zip_cons_cons, List.zip_nil_left, List.mem_singleton,
      iSup_iSup_eq_left]
  have h₂ : (⨆ z ∈ (places (noEnd (V := V))).zip (ends noEnd), legFigure true z.1 z.2) =
      (⊥ : Figure V) := by
    simp only [places, ends, List.zip_nil_left, List.not_mem_nil, iSup_false, iSup_bot]
  rw [figure, h₁, h₂, sup_bot_eq]
  exact Prod.ext (union_empty _) (empty_union _)

/-- The straight ribbon is attached to the middle of the base. -/
theorem middle_mem_attachments_straight : middle ∈ attachments (straight f).figure := by
  rw [figure_coupon_noEnd oneEnd Block.one (𝟙_ V, true) rfl rfl]
  refine ⟨_, rfl, _, ⟨1, right_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
  show square (1 / 2, 0) = leg false (Block.one.app (1 / 2, 1 / 2)).2 1
  norm_num [square, leg, Block.app_one]

/-- The vertical ribbon that slides to its new place. -/
theorem figure_widen : (RibbonDiagramB.struct (widen (V := V))).figure =
    (point (𝟙_ V, true)).tubeFigure (Block.slide Block.one (Block.lHalf.comp Block.one)) := by
  simp only [figure, places, ends, List.map_cons, List.map_nil, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, iSup_iSup_eq_left]

/-- The other ribbon is not attached to the middle of the base. -/
theorem middle_notMem_attachments_slanted : middle ∉ attachments (slanted f).figure := by
  rintro ⟨w, hw, z, hz, e⟩
  rw [figure, figure, figure_struct_eq_bot (𝟙 noEnd) rfl, figure_widen,
    figure_coupon_noEnd wideEnd (Block.lHalf.comp Block.one) (𝟙_ V, true) rfl rfl] at hw hz
  rcases hw with ⟨w, hw, rfl⟩ | ⟨_, ⟨w, rfl, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
  · rw [Boundary.tubeFigure_snd] at hw
    exact hw
  · rcases hz with ⟨z, hz, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩
    · have h : (z.1, z.2.2.2) ∈ ((point (𝟙_ V, true)).tubeFigure
          (Block.slide Block.one (Block.lHalf.comp Block.one))).points := mem_image_of_mem _ hz
      rw [Boundary.points_tubeFigure] at h
      obtain ⟨_, -, t, ht, h⟩ := h
      have e₁ : (level true + (level false + (1 / 3 + 0 / 3)) / 2) / 2 =
          (level false + z.1.2.2) / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      have e₂ : z.1.2.2 = t := congrArg (fun p : (ℝ × ℝ × ℝ) × V => p.1.2.2) h
      norm_num [level] at e₁
      linarith [ht.2]
    · obtain ⟨s, hs, x, hx, b, hb, c, rfl⟩ := hz
      have e₁ : (1 / 4 + (1 / 2) / 2 : ℝ) = ((Block.lHalf.comp Block.one).app (1 / 2, 1 / 2)).2 +
          smoothStep (1 / 3) (2 / 3) s *
            (1 / 4 - ((Block.lHalf.comp Block.one).app (1 / 2, 1 / 2)).2 / 2) :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
      rw [Block.app_comp, Block.app_one] at e₁
      norm_num [Block.lHalf, Block.rect, Block.app] at e₁
      linarith [smoothStep_le_one (1 / 3) (2 / 3) s]
    · exact hw
  · exact hw

variable (V) in
/-- **Deformations need not be motions of space** that carry the squares of the coupons along point
by point. -/
theorem exists_isDeformableTo_not_isomorphic :
    ∃ (A B : Boundary V) (D D' : Diagram A B),
      D.IsDeformableTo D' ∧ ¬ PointwiseIsomorphic D D' := by
  let f : obj (wideEnd (V := V)) ⟶ obj (noEnd (V := V)) := (ρ_ (𝟙_ V)).hom
  obtain ⟨D, hD⟩ := isDrawn (slanted f)
  obtain ⟨D', hD'⟩ := isDrawn (straight f)
  refine ⟨_, _, D, D', RibbonPresentation.isDeformableTo_of_isotopicB
    (IsotopicB.coupon_struct _ _ _) hD hD', fun h => ?_⟩
  have e := attachments_eq_of_isomorphic h
  rw [hD, hD'] at e
  exact middle_notMem_attachments_slanted f (e ▸ middle_mem_attachments_straight f)

end Published3.Links.CouponPlaces
