/-
The ribbon graphs coloured by a monoidal category with duals, cut into slices.
-/
import Canon.Lemmas.Links3.Tangle.GraphReadingFunctor
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.RibbonDiagram.GraphCat

/-!
# Ribbon graphs cut into slices

Let `C` be a monoidal category with duals.  A ribbon graph coloured by `C`, written as an expression
in elementary graphs (`RibbonDiagramB C`), is cut into slices: this gives a functor from the
category `RibbonDiagramB.GraphCat C` to the category `RibbonGraphCat` for the colours `C` and the
coupons that are named by the morphisms of `C` between the objects of two rows of ends.
-/

universe v u

namespace Published3.GraphSlices

open CategoryTheory MonoidalCategory RibbonDiagramB Diagram.Layered

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of signed colours of a row of ends, bracketed to the right. -/
def row (s : List (TangleEnd C)) : FreeMonoidalCategory (C × Bool) :=
  GraphReading.row _root_.id s

variable (C)

/-- The coupons coloured by `C`: a coupon has a row of ends below, a row of ends above and a
morphism of `C` between the objects of the two rows for its colour. -/
structure Coupon where
  /-- The ends below the coupon. -/
  bot : List (TangleEnd C)
  /-- The ends above the coupon. -/
  top : List (TangleEnd C)
  /-- The colour of the coupon. -/
  hom : obj (row bot) ⟶ obj (row top)

/-- The category of coloured ribbon graphs for the colours and the coupons of `C`. -/
abbrev Sliced : Type u :=
  RibbonGraphCat (Coupon.bot (C := C)) Coupon.top

variable {C}

/-- The row of ends of a bracketed row of signed colours. -/
def endsRow (X : FreeMonoidalCategory (C × Bool)) : Sliced C :=
  ⟨ends X⟩

/-- The rebracketing between rows with the same ends, in `C`. -/
noncomputable def objRebracket {X Y : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y) :
    obj X ⟶ obj Y :=
  rowMap (nonempty_hom_of_ends_eq h).some

/-- The entries of the row of a row of ends. -/
theorem ends_row (s : List (TangleEnd C)) : ends (row s) = s :=
  (GraphReading.ends_row _root_.id s).trans (List.map_id s)

/-- The coupon for a morphism of `C` between the objects of two bracketed rows. -/
noncomputable def couponOf (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) : Coupon C :=
  ⟨ends X, ends Y, objRebracket (ends_row (ends X)) ≫ f ≫ objRebracket (ends_row (ends Y)).symm⟩

/-- The ribbon graph of an expression in elementary graphs, cut into slices. -/
noncomputable def slice : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    (endsRow X ⟶ endsRow Y)
  | _, _, .id X => 𝟙 (endsRow X)
  | _, _, .comp f g => slice f ≫ slice g
  | _, _, .tensor f g => slice f ⊗ₘ slice g
  | _, _, .struct s => (RibbonGraphCat.strands (ends_eq_of_hom s)).hom
  | _, _, .crossing X Y => (β_ (endsRow X) (endsRow Y)).hom
  | _, _, .crossingInv X Y => (β_ (endsRow X) (endsRow Y)).inv
  | _, _, .twist X => (RibbonGraphCat.twist _ _).hom.app (endsRow X)
  | _, _, .twistInv X => (RibbonGraphCat.twist _ _).inv.app (endsRow X)
  | _, _, .cup V => η_ (endsRow (.of (V, true))) ((endsRow (.of (V, true)))ᘁ : Sliced C)
  | _, _, .cap V => ε_ (endsRow (.of (V, true))) ((endsRow (.of (V, true)))ᘁ : Sliced C)
  | _, _, .coupon X Y f => RibbonGraphCat.homMk (SlicedTangle.ofElementary (.inl (couponOf X Y f)))

/-- Rebracketings in `C` compose. -/
theorem objRebracket_comp_rowMap {X Y Z : FreeMonoidalCategory (C × Bool)} (h : ends X = ends Y)
    (s : Y ⟶ Z) : objRebracket h ≫ rowMap s = objRebracket (h.trans (ends_eq_of_hom s)) :=
  (rowMap_comp _ _).symm.trans (rowMap_eq _ _)

/-- Rebracketings in `C` compose. -/
theorem rowMap_comp_objRebracket {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (h : ends Y = ends Z) : rowMap s ≫ objRebracket h = objRebracket ((ends_eq_of_hom s).trans h) :=
  (rowMap_comp _ _).symm.trans (rowMap_eq _ _)

/-- The coupon for a morphism, when its rows of ends are written in another way. -/
theorem couponOf_eq {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
    {r t : List (TangleEnd C)} (hr : ends X = r) (ht : ends Y = t) : couponOf X Y f =
      ⟨r, t, objRebracket ((ends_row r).trans hr.symm) ≫ f ≫
        objRebracket (ht.trans (ends_row t).symm)⟩ := by
  subst hr ht
  rfl

/-- A coupon does not see the brackets of its rows. -/
theorem couponOf_rowMap_comp {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (s : X' ⟶ X)
    (f : obj X ⟶ obj Y) (s' : Y ⟶ Y') :
    couponOf X' Y' (rowMap s ≫ f ≫ rowMap s') = couponOf X Y f := by
  rw [couponOf_eq f (ends_eq_of_hom s).symm (ends_eq_of_hom s'), couponOf, Category.assoc,
    Category.assoc, ← Category.assoc (objRebracket _), objRebracket_comp_rowMap,
    rowMap_comp_objRebracket]

/-- Every coupon is the coupon for its morphism. -/
theorem couponOf_row (k : Coupon C) : couponOf (row k.bot) (row k.top) k.hom = k := by
  have h (X : FreeMonoidalCategory (C × Bool)) :
      objRebracket (rfl : ends X = ends X) = 𝟙 (obj X) :=
    (rowMap_eq _ _).trans (rowMap_id X)
  rw [couponOf_eq k.hom (ends_row k.bot) (ends_row k.top), h, h, Category.id_comp, Category.comp_id]

/-- Isotopic expressions are cut into isotopic sliced diagrams. -/
theorem slice_eq_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y}
    (h : IsotopicB D D') : slice D = slice D' := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id X Y => exact id_tensorHom_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | struct_id X => rfl
  | struct_comp s s' => rfl
  | struct_tensor s s' => rfl
  | alpha_naturality f g h => exact associator_naturality _ _ _
  | lambda_naturality f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rho_naturality f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | coupon_struct s f s' =>
    exact RibbonGraphCat.homMk_eq_of_word
      (congrArg (fun k => [([], Piece.node k, [])]) (couponOf_rowMap_comp s f s').symm)
  | crossing_crossingInv X Y => exact Iso.hom_inv_id _
  | crossingInv_crossing X Y => exact Iso.inv_hom_id _
  | crossing_naturality f g => exact BraidedCategory.braiding_naturality _ _
  | hexagon_forward X Y Z =>
    have h := BraidedCategory.hexagon_forward (endsRow X) (endsRow Y) (endsRow Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | hexagon_reverse X Y Z =>
    have h := BraidedCategory.hexagon_reverse (endsRow X) (endsRow Y) (endsRow Z)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_twistInv X => exact Iso.hom_inv_id_app (RibbonGraphCat.twist _ _) _
  | twistInv_twist X => exact Iso.inv_hom_id_app (RibbonGraphCat.twist _ _) _
  | twist_naturality f => exact (RibbonGraphCat.twist _ _).hom.naturality (slice f)
  | twist_tensor X Y => exact RibbonGraphCat.isTwist_twist _ _
  | cup_cap V =>
    have h := ExactPairing.evaluation_coevaluation (endsRow (.of (V, true)))
      ((endsRow (.of (V, true)))ᘁ : Sliced C)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | cap_cup V =>
    have h := ExactPairing.coevaluation_evaluation (endsRow (.of (V, true)))
      ((endsRow (.of (V, true)))ᘁ : Sliced C)
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h
  | twist_cup V =>
    have h2 := coevaluation_comp_rightAdjointMate
      ((RibbonGraphCat.twist _ _).hom.app (endsRow (.of (V, true))))
    rw [RibbonGraphCat.isRibbon_twist.2 (endsRow (.of (V, true))), ← tensorHom_id,
      ← id_tensorHom] at h2
    exact h2.symm

/-- The coupon of a sliced ribbon graph as a ribbon graph. -/
def couponHom (k : Coupon C) :
    GraphReading.row _root_.id k.bot ⟶ GraphReading.row (C := C) _root_.id k.top :=
  Row.mk (.coupon (row k.bot) (row k.top) k.hom)

/-- The entries of a bracketed row, when the colours are kept. -/
theorem ends_eq_map (X : FreeMonoidalCategory (C × Bool)) :
    ends X = (endsRow X).ends.map (Prod.map _root_.id _root_.id) :=
  (List.map_id _).symm

/-- Vertical strands are read as vertical strands. -/
theorem readsHom_id (X : Row C) : GraphReading.ReadsHom couponHom (𝟙 (endsRow X)) (𝟙 X) :=
  .strands (X := endsRow X) rfl (𝟙 X) (ends_eq_map X)

/-- A coupon is read as the coupon, up to the brackets of its rows. -/
theorem agree_couponHom (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    Row.Agree (Row.mk (.coupon X Y f)) (couponHom (couponOf X Y f)) := by
  let s := (nonempty_hom_of_ends_eq (ends_row (ends X))).some
  let s' := (nonempty_hom_of_ends_eq (ends_row (ends Y)).symm).some
  have h₁ : Row.IsRebracketing (Row.ofStruct (C := C) s) := ⟨s, rfl⟩
  have h₂ : Row.IsRebracketing (Row.ofStruct (C := C) s') := ⟨s', rfl⟩
  have h : Row.ofStruct s ≫ Row.mk (.coupon X Y f) ≫ Row.ofStruct s' = couponHom (couponOf X Y f) :=
    Row.sound (IsotopicB.coupon_struct s f s')
  rw [← h]
  exact ((Row.Agree.of_comp_left (ha := h₁) _ _).trans (.of_comp_right (hb := h₂) _ _)).symm

attribute [local instance] GraphReading.pairing in
/-- An expression in elementary graphs, cut into slices, is read as the given ribbon graph. -/
theorem readsHom_slice {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) :
    GraphReading.ReadsHom couponHom (slice D) (Row.mk D) := by
  induction D with
  | id X => exact readsHom_id X
  | comp f g ihf ihg => exact ihf.comp ihg
  | tensor f g ihf ihg => exact ihf.tensor ihg
  | @struct X Y s => 
    have : Row.IsRebracketing (Row.ofStruct s) := ⟨s, rfl⟩
    exact .strands (ends_eq_of_hom s) (Row.ofStruct s) (ends_eq_map X)
  | crossing X Y => exact .braiding_hom (ends_eq_map X) (ends_eq_map Y)
  | crossingInv X Y => exact .braiding_inv (ends_eq_map X) (ends_eq_map Y)
  | twist X =>
    rw [slice, RibbonGraphCat.twist_hom_app]
    exact .twistHom (ends_eq_map X)
  | twistInv X =>
    have h : GraphReading.ReadsHom couponHom ((RibbonGraphCat.twist _ _).hom.app (endsRow X))
        (Row.twist.hom.app X) := by
      rw [RibbonGraphCat.twist_hom_app]
      exact .twistHom (ends_eq_map X)
    exact h.inv (Iso.hom_inv_id_app _ _) (Iso.inv_hom_id_app Row.twist (X : Row C))
  | cup V => exact .homMk (GraphReading.Reads.cup (V, true))
  | cap V => exact .homMk (GraphReading.Reads.cap (V, true))
  | coupon X Y f =>
    exact .agree (.homMk (GraphReading.Reads.node (couponOf X Y f))) (agree_couponHom X Y f)

/-- Expressions that are cut into isotopic sliced diagrams are isotopic. -/
theorem isotopicB_of_slice_eq {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y}
    (h : slice D = slice D') : IsotopicB D D' :=
  Row.isotopic ((readsHom_slice D).eq (h ▸ readsHom_slice D'))

/-- The word `w` of simple tangles is a sliced diagram of the expression `D`. -/
def IsSliced {X Y : FreeMonoidalCategory (C × Bool)} (w : List (SimpleTangle C (Coupon C)))
    (D : RibbonDiagramB C X Y) : Prop :=
  ∃ h : IsPath TangleEnd.flip Coupon.bot Coupon.top (ends X) w (ends Y),
    slice D = RibbonGraphCat.homMk ⟨w, h⟩

/-- The evaluation of a row on the other side, as a composite of the twist, the braiding and the
evaluation. -/
theorem twist_comp_braiding_comp_evaluation (X : Sliced C) :
    ((RibbonGraphCat.twist _ _).hom.app X ⊗ₘ 𝟙 (Xᘁ : Sliced C)) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (RibbonGraphCat.exactPairingDual X).evaluation' := by
  rw [RibbonGraphCat.twist_hom_app, tensorHom_id]
  exact curlMorphism_whiskerRight_comp X Xᘁ _

/-- The coevaluation of a row on the other side, as a composite of the coevaluation, the inverse
braiding and the inverse twist. -/
theorem coevaluation_comp_braiding_comp_twist (X : Sliced C) :
    η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ (𝟙 (Xᘁ : Sliced C) ⊗ₘ (RibbonGraphCat.twist _ _).inv.app X) =
      (RibbonGraphCat.exactPairingDual X).coevaluation' := by
  have h := ExactPairing.coevaluation_eq_of_evaluation_eq
    (Pivotal.twistedSwap X (Xᘁ : Sliced C) ((RibbonGraphCat.twist _ _).app X))
      (RibbonGraphCat.exactPairingDual X) (by
        refine Eq.trans ?_ (twist_comp_braiding_comp_evaluation X)
        rw [tensorHom_id]
        rfl)
  rw [id_tensorHom]
  exact (Category.assoc _ _ _).symm.trans h

/-- Every elementary tangle is a sliced diagram of an expression. -/
theorem exists_isSliced_piece (g : ElementaryTangle C (Coupon C)) :
    ∃ (X Y : FreeMonoidalCategory (C × Bool)) (D : RibbonDiagramB C X Y),
      IsSliced [([], g, [])] D := by
  match g with
  | .inl k =>
    refine ⟨row k.bot, row k.top, .coupon _ _ k.hom, ?_, ?_⟩
    · rw [ends_row, ends_row]
      exact (SlicedTangle.ofElementary (.inl k)).2
    · exact RibbonGraphCat.homMk_eq_of_word
        (congrArg (fun k => [([], Piece.node k, [])]) (couponOf_row k))
  | .inr (.inl (V, true)) =>
    exact ⟨_, _, .cap V, (SlicedTangle.ofElementary (.cap (V, true))).2, rfl⟩
  | .inr (.inl (V, false)) =>
    exact ⟨_, _, ((twist (.of (V, true))).tensor (.id (.of (V, false)))).comp
      ((crossing _ _).comp (cap V)), (SlicedTangle.ofElementary (.cap (V, false))).2,
        twist_comp_braiding_comp_evaluation (endsRow (.of (V, true)))⟩
  | .inr (.inr (.inl (V, true))) =>
    exact ⟨_, _, .cup V, (SlicedTangle.ofElementary (.cup (V, true))).2, rfl⟩
  | .inr (.inr (.inl (V, false))) =>
    exact ⟨_, _, (cup V).comp ((crossingInv (.of (V, false)) (.of (V, true))).comp
      ((RibbonDiagramB.id (.of (V, false))).tensor (twistInv (.of (V, true))))),
        (SlicedTangle.ofElementary (.cup (V, false))).2,
          coevaluation_comp_braiding_comp_twist (endsRow (.of (V, true)))⟩
  | .inr (.inr (.inr (a, b, true))) =>
    exact ⟨_, _, .crossing (.of a) (.of b), (SlicedTangle.ofElementary (.cross a b true)).2, rfl⟩
  | .inr (.inr (.inr (a, b, false))) =>
    exact ⟨_, _, .crossingInv (.of b) (.of a), (SlicedTangle.ofElementary (.cross a b false)).2,
      rfl⟩

/-- Every sliced diagram comes from an expression. -/
theorem exists_isSliced (w : List (SimpleTangle C (Coupon C)))
    {X Y : FreeMonoidalCategory (C × Bool)}
    (h : IsPath TangleEnd.flip Coupon.bot Coupon.top (ends X) w (ends Y)) :
    ∃ D : RibbonDiagramB C X Y, IsSliced w D := by
  induction w generalizing X with
  | nil =>
    exact ⟨.struct (nonempty_hom_of_ends_eq h).some, h, rfl⟩
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    obtain ⟨A, B, D, hD, e⟩ := exists_isSliced_piece g
    have hA : ends X = ends ((row p).tensor (A.tensor (row q))) := by
      rw [h.1]
      simp [ends, ends_row, hD.1, Layer.dom]
    have hB : Layer.cod TangleEnd.flip Coupon.top (p, g, q) =
        ends ((row p).tensor (B.tensor (row q))) := by
      simp [ends, ends_row, ← show _ = ends B from hD.2, Layer.cod]
    obtain ⟨D', hD', e'⟩ := ih (X := (row p).tensor (B.tensor (row q))) (hB ▸ h.2)
    refine ⟨(struct (nonempty_hom_of_ends_eq hA).some).comp
      (((RibbonDiagramB.id (row p)).tensor (D.tensor (.id (row q)))).comp D'), h, ?_⟩
    rw [slice, slice, slice, slice, slice, slice, slice, e, e']
    refine RibbonGraphCat.homMk_eq_of_word ?_
    simp [SlicedTangle.comp, SlicedTangle.tensor, SlicedTangle.id, SlicedTangle.whiskerLeft,
      SlicedTangle.whiskerRight, Layer.whisker, endsRow, ends_row]

variable (C)

/-- The functor that cuts ribbon graphs into slices. -/
noncomputable def slices : GraphCat C ⥤ Sliced C where
  obj X := endsRow X
  map {X Y} f := Quotient.lift (s := GraphCat.isotopy X Y) slice
    (fun _ _ h => slice_eq_of_isotopic h) f
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨D, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨D', rfl⟩ := GraphCat.Hom.mk_surjective g
    rfl

instance : (slices C).Faithful where
  map_injective {X Y f g} h := by
    obtain ⟨D, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨D', rfl⟩ := GraphCat.Hom.mk_surjective g
    exact GraphCat.Hom.sound (isotopicB_of_slice_eq h)

instance : (slices C).Full where
  map_surjective {X Y} f := by
    obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
    obtain ⟨D, _, hD⟩ := exists_isSliced T.1 (X := X) (Y := Y) T.2
    exact ⟨GraphCat.homMk D, hD⟩

instance : (slices C).EssSurj where
  mem_essImage X := ⟨row X.ends, ⟨RibbonGraphCat.strands (ends_row X.ends)⟩⟩

/-- Cutting ribbon graphs into slices is an equivalence of categories. -/
instance : (slices C).IsEquivalence where

/-- Cutting ribbon graphs into slices is a monoidal functor. -/
noncomputable instance : (slices C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.refl _
      μIso_hom_natural_left f Z := by
        obtain ⟨D, rfl⟩ := GraphCat.Hom.mk_surjective f
        exact (Category.comp_id _).trans ((tensorHom_id _ _).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right Z f := by
        obtain ⟨D, rfl⟩ := GraphCat.Hom.mk_surjective f
        exact (Category.comp_id _).trans ((id_tensorHom _ _).symm.trans (Category.id_comp _).symm)
      associativity X Y Z := rfl
      left_unitality X := rfl
      right_unitality X := rfl }

end Published3.GraphSlices
