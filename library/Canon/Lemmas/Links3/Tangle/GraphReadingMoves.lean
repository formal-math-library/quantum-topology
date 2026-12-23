/-
Isotopic sliced diagrams are read as the same morphism of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.BundleCrossing
import Canon.Lemmas.Links3.Tangle.GraphReading
import Canon.Lemmas.Links3.Tangle.TurnedDiagram
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.TensorCat.DualKink
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.TensorCat.TwistedEvaluationTensor
import Canon.ModifiedTrace

/-!
# The readings of isotopic sliced diagrams

The two sides of every move of sliced diagrams of ribbon graphs are read as the same morphism of the
category `RibbonDiagramB.Row C` of coloured ribbon graphs.
-/

universe v u w w'

namespace Published3.GraphReading

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonDiagramB.Row Diagram.Layered

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {F : I → C} {bot top : K → List (TangleEnd I)}
  (G : ∀ k, row F (bot k) ⟶ row F (top k))

attribute [local instance] pairing

/-- Two elementary tangles side by side. -/
theorem haveCommonReading_interchange (g h : ElementaryTangle I K) (m : List (TangleEnd I)) :
    HaveCommonReading G [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])]
      [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)] := by
  have h₁ := ((Reads.piece (G := G) g).whiskerRight (m ++ h.bottom bot)
    (Q := row F m ⊗ pieceBot F bot h) (by simp [ends_tensor, ends_row, ends_pieceBot]))
  have h₂ := ((Reads.piece (G := G) h).whiskerLeft (g.top top ++ m)
    (P := pieceTop F top g ⊗ row F m) (by simp [ends_tensor, ends_row, ends_pieceTop]))
  have h₃ := ((Reads.piece (G := G) g).whiskerRight (m ++ h.top top)
    (Q := row F m ⊗ pieceTop F top h) (by simp [ends_tensor, ends_row, ends_pieceTop]))
  have h₄ := ((Reads.piece (G := G) h).whiskerLeft (g.bottom bot ++ m)
    (P := pieceBot F bot g ⊗ row F m) (by simp [ends_tensor, ends_row, ends_pieceBot]))
  have h₅ := (h₁.comp ((h₂.copy (List.append_assoc _ _ _) rfl rfl).of_comp_left
    (α_ _ _ _).inv)).copy rfl (w' := [([], g, m ++ h.bottom bot), (g.top top ++ m, h, [])])
      (by simp [Layer.whisker]) rfl
  have h₆ := ((h₄.comp ((h₃.copy (List.append_assoc _ _ _).symm rfl
    (List.append_assoc _ _ _).symm).of_comp_left (α_ _ _ _).hom)).of_comp_left (α_ _ _ _).inv).copy
      (List.append_assoc _ _ _) (w' := [(g.bottom bot ++ m, h, []), ([], g, m ++ h.top top)])
        (by simp [Layer.whisker]) rfl
  refine .of_eq h₅ (h₆.of_comp_right (α_ _ _ _).inv) ?_
  simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc]

/-- A strand that turns up, down and up again. -/
theorem haveCommonReading_zigzag (x : TangleEnd I) :
    HaveCommonReading G [([], Piece.cup x, [x]), ([x], Piece.cap x, [])] [] :=
  .of_eq (((Reads.cup (G := G) x).whiskerRight [x] (Q := signed F x) rfl).comp
      (((Reads.cap (G := G) x).whiskerLeft [x] (P := signed F x) rfl).of_comp_left
        (α_ _ _ _).hom)) (.nil ((λ_ (signed F x)).hom ≫ (ρ_ (signed F x)).inv) rfl)
    (ExactPairing.evaluation_coevaluation (signed F x) (signed F x.flip))

/-- A strand that turns down, up and down again. -/
theorem haveCommonReading_zigzag' (x : TangleEnd I) :
    HaveCommonReading G [([x.flip], Piece.cup x, []), ([], Piece.cap x, [x.flip])] [] :=
  .of_eq (((Reads.cup (G := G) x).whiskerLeft [x.flip] (P := signed F x.flip) rfl).comp
      (((Reads.cap (G := G) x).whiskerRight [x.flip] (Q := signed F x.flip)
        rfl).of_comp_left (α_ _ _ _).inv))
    (.nil ((ρ_ (signed F x.flip)).hom ≫ (λ_ (signed F x.flip)).inv) rfl)
    (ExactPairing.coevaluation_evaluation (signed F x) (signed F x.flip))

/-- A strand that crosses one leg of a cap, or the other one. -/
theorem haveCommonReading_cap (z x : TangleEnd I) (over : Bool) :
    HaveCommonReading G [([x.flip], Piece.cross z x over, []), ([], Piece.cap x, [z])]
      [([], Piece.cross x.flip z (!over), [x]), ([z], Piece.cap x, [])] := by
  have h₁ := ((Reads.cross (G := G) z x over).whiskerLeft [x.flip]
    (P := signed F x.flip) rfl).comp ((((Reads.cap (G := G) x).whiskerRight [z]
      (Q := signed F z) rfl).of_comp_right (λ_ _).hom).of_comp_left (α_ _ _ _).inv)
  have h₂ := (((Reads.cross (G := G) x.flip z (!over)).whiskerRight [x]
    (Q := signed F x) rfl).comp ((((Reads.cap (G := G) x).whiskerLeft [z]
      (P := signed F z) rfl).of_comp_right (ρ_ _).hom).of_comp_left (α_ _ _ _).hom)).of_comp_left
        (α_ _ _ _).inv
  refine .of_eq h₁ h₂ ?_
  cases over
  · exact @Pivotal.whiskerLeft_braiding_comp_cap (Row C) _ _ (reverseBraiding (Row C))
      (signed F x.flip) (signed F x) (signed F z) (ε_ (signed F x) (signed F x.flip))
  · exact Pivotal.whiskerLeft_braiding_comp_cap (signed F x.flip) (signed F x) (signed F z)
      (ε_ (signed F x) (signed F x.flip))

/-- A strand that crosses one leg of a cup, or the other one. -/
theorem haveCommonReading_cup (z x : TangleEnd I) (over : Bool) :
    HaveCommonReading G [([z], Piece.cup x, []), ([], Piece.cross z x over, [x.flip])]
      [([], Piece.cup x, [z]), ([x], Piece.cross x.flip z (!over), [])] := by
  have h₁ := (((Reads.cup (G := G) x).whiskerLeft [z] (P := signed F z) rfl).comp
    (((Reads.cross (G := G) z x over).whiskerRight [x.flip] (Q := signed F x.flip)
      rfl).of_comp_left (α_ _ _ _).inv)).of_comp_left (ρ_ _).inv
  have h₂ := ((Reads.cup (G := G) x).whiskerRight [z] (Q := signed F z) rfl).comp
    ((((Reads.cross (G := G) x.flip z (!over)).whiskerLeft [x] (P := signed F x)
      rfl).of_comp_right (α_ _ _ _).inv).of_comp_left (α_ _ _ _).hom)
  refine .of_eq h₁ (h₂.of_comp_left (λ_ _).inv) ?_
  cases over
  · exact @Pivotal.cup_comp_whiskerRight_braiding (Row C) _ _ (reverseBraiding (Row C))
      (signed F x) (signed F x.flip) (signed F z) (η_ (signed F x) (signed F x.flip))
  · exact Pivotal.cup_comp_whiskerRight_braiding (signed F x) (signed F x.flip) (signed F z)
      (η_ (signed F x) (signed F x.flip))

/-- Two opposite crossings of two strands. -/
theorem haveCommonReading_cancel (x y : TangleEnd I) (over : Bool) :
    HaveCommonReading G [([], Piece.cross x y over, []), ([], Piece.cross y x (!over), [])] [] := by
  refine .of_eq ((Reads.cross (G := G) x y over).comp
    (Reads.cross (G := G) y x (!over))) (.nil (𝟙 (signed F x ⊗ signed F y)) rfl) ?_
  cases over
  · exact Iso.inv_hom_id _
  · exact Iso.hom_inv_id _

/-- Three strands that cross each other. -/
theorem haveCommonReading_triangle (x y z : TangleEnd I) (over : Bool) :
    HaveCommonReading G [([], Piece.cross x y over, [z]), ([y], Piece.cross x z over, []),
        ([], Piece.cross y z over, [x])]
      [([x], Piece.cross y z over, []), ([], Piece.cross x z over, [y]),
        ([z], Piece.cross x y over, [])] := by
  have h₁ := (((Reads.cross (G := G) x y over).whiskerRight [z] (Q := signed F z)
    rfl).comp ((((Reads.cross (G := G) x z over).whiskerLeft [y] (P := signed F y)
      rfl).comp ((((Reads.cross (G := G) y z over).whiskerRight [x] (Q := signed F x)
        rfl).of_comp_right (α_ _ _ _).hom).of_comp_left (α_ _ _ _).inv)).of_comp_left
          (α_ _ _ _).hom)).of_comp_left (α_ _ _ _).inv
  have h₂ := ((Reads.cross (G := G) y z over).whiskerLeft [x] (P := signed F x)
    rfl).comp ((((Reads.cross (G := G) x z over).whiskerRight [y] (Q := signed F y)
      rfl).comp (((Reads.cross (G := G) x y over).whiskerLeft [z] (P := signed F z)
        rfl).of_comp_left (α_ _ _ _).hom)).of_comp_left (α_ _ _ _).inv)
  refine .of_eq h₁ h₂ ?_
  cases over
  · exact @BraidedCategory.yang_baxter (Row C) _ _ (reverseBraiding (Row C)) (signed F x)
      (signed F y) (signed F z)
  · exact BraidedCategory.yang_baxter (signed F x) (signed F y) (signed F z)

/-- Crossing the empty row changes nothing. -/
theorem crossHom_unit_right (X : Row C) (over : Bool) :
    crossHom X (𝟙_ (Row C)) over = (ρ_ X).hom ≫ (λ_ X).inv := by
  cases over
  · exact @braiding_tensorUnit_right (Row C) _ _ (reverseBraiding (Row C)) X
  · exact braiding_tensorUnit_right X

/-- A row crosses two rows one after the other. -/
theorem crossHom_tensor_right (X Y Z : Row C) (over : Bool) : crossHom X (Y ⊗ Z) over =
    (α_ X Y Z).inv ≫ crossHom X Y over ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ crossHom X Z over ≫
      (α_ Y Z X).inv := by
  cases over
  · exact @BraidedCategory.braiding_tensor_right_hom (Row C) _ _ (reverseBraiding (Row C)) X Y Z
  · exact BraidedCategory.braiding_tensor_right_hom X Y Z

/-- Two rows cross a row one after the other. -/
theorem crossHom_tensor_left (X Y Z : Row C) (over : Bool) : crossHom (X ⊗ Y) Z over =
    (α_ X Y Z).hom ≫ X ◁ crossHom Y Z over ≫ (α_ X Z Y).inv ≫ crossHom X Z over ▷ Y ≫
      (α_ Z X Y).hom := by
  cases over
  · exact @BraidedCategory.braiding_tensor_left_hom (Row C) _ _ (reverseBraiding (Row C)) X Y Z
  · exact BraidedCategory.braiding_tensor_left_hom X Y Z

/-- A morphism slides across a row. -/
theorem whiskerLeft_comp_crossHom (X : Row C) {Y Z : Row C} (f : Y ⟶ Z) (over : Bool) :
    X ◁ f ≫ crossHom X Z over = crossHom X Y over ≫ f ▷ X := by
  cases over
  · exact @BraidedCategory.braiding_naturality_right (Row C) _ _ (reverseBraiding (Row C)) X Y Z f
  · exact BraidedCategory.braiding_naturality_right X f

/-- A strand that crosses a row of strands is read as the crossing of the two rows. -/
theorem Reads.pass (z : TangleEnd I) (over : Bool) (s : List (TangleEnd I)) :
    Reads G (z :: s) (Layer.pass z over [] s) (s ++ [z])
      (crossHom (signed F z) (row F s) over) := by
  induction s with
  | nil =>
    have h := Reads.nil (G := G) (s := [z]) ((ρ_ (signed F z)).hom ≫ (λ_ (signed F z)).inv) rfl
    rwa [← crossHom_unit_right (signed F z) over] at h
  | cons a s ih =>
    have h₁ := (Reads.cross (G := G) z a over).whiskerRight s (Q := row F s) rfl
    have h₂ := ih.whiskerLeft [a] (P := signed F a) rfl
    refine ((((h₁.comp (h₂.of_comp_left (α_ _ _ _).hom)).of_comp_left (α_ _ _ _).inv
      ).of_comp_right (α_ _ _ _).inv).copy rfl ?_ rfl).agree ?_
    · rw [Layer.pass, pass_eq_map z over ([] ++ [a])]
      rfl
    · simp only [row, crossHom_tensor_right, Category.assoc]
      exact .refl _

/-- A strand that crosses the strands above a coupon, or those below it. -/
theorem haveCommonReading_slide (z : TangleEnd I) (k : K) (over : Bool) :
    HaveCommonReading G (([z], Piece.node k, []) :: Layer.pass z over [] (top k))
      (Layer.pass z over [] (bot k) ++ [([], Piece.node k, [z])]) :=
  .of_eq (((Reads.node k).whiskerLeft [z] (P := signed F z) rfl).comp (.pass G z over (top k)))
    ((Reads.pass G z over (bot k)).comp ((Reads.node k).whiskerRight [z] (Q := signed F z) rfl))
    (whiskerLeft_comp_crossHom (signed F z) (G k) over)

attribute [local instance] rightRigid

/-- The curls on the two sides of a strand, with the same crossing. -/
theorem haveCommonReading_curl (a : TangleEnd I) (over : Bool) :
    HaveCommonReading G
      [([a], Piece.cup a, []), ([], Piece.cross a a over, [a.flip]), ([a], Piece.cap a.flip, [])]
      [([], Piece.cup a.flip, [a]), ([a.flip], Piece.cross a a over, []),
        ([], Piece.cap a, [a])] := by
  obtain ⟨i, _ | _⟩ := a
  · have h₁ := (((Reads.cup (G := G) (i, false)).whiskerLeft [(i, false)] (P := neg (F i)) rfl).comp
      ((((Reads.cross (G := G) (i, false) (i, false) over).whiskerRight [(i, true)] (Q := pos (F i))
        rfl).comp ((((Reads.cap (G := G) (i, true)).whiskerLeft [(i, false)] (P := neg (F i))
          rfl).of_comp_right (ρ_ (neg (F i))).hom).of_comp_left
            (α_ (neg (F i)) (neg (F i)) (pos (F i))).hom)).of_comp_left
              (α_ (neg (F i)) (neg (F i)) (pos (F i))).inv)).of_comp_left (ρ_ (neg (F i))).inv
    have h₂ := (((Reads.cup (G := G) (i, true)).whiskerRight [(i, false)] (Q := neg (F i)) rfl).comp
      ((((Reads.cross (G := G) (i, false) (i, false) over).whiskerLeft [(i, true)] (P := pos (F i))
        rfl).comp ((((Reads.cap (G := G) (i, false)).whiskerRight [(i, false)] (Q := neg (F i))
          rfl).of_comp_right (λ_ (neg (F i))).hom).of_comp_left
            (α_ (pos (F i)) (neg (F i)) (neg (F i))).inv)).of_comp_left
              (α_ (pos (F i)) (neg (F i)) (neg (F i))).hom)).of_comp_left (λ_ (neg (F i))).inv
    refine .of_eq h₁ h₂ ?_
    cases over
    · exact (isRibbon.rightPartialTrace_braiding_inv_self_dual (pos (F i))).trans
        (isRibbon.leftPartialTrace_braiding_inv_self_dual (pos (F i))).symm
    · exact (isRibbon.rightPartialTrace_braiding_self_dual (pos (F i))).trans
        (isRibbon.leftPartialTrace_braiding_self_dual (pos (F i))).symm
  · have h₁ := (((Reads.cup (G := G) (i, true)).whiskerLeft [(i, true)] (P := pos (F i)) rfl).comp
      ((((Reads.cross (G := G) (i, true) (i, true) over).whiskerRight [(i, false)] (Q := neg (F i))
        rfl).comp ((((Reads.cap (G := G) (i, false)).whiskerLeft [(i, true)] (P := pos (F i))
          rfl).of_comp_right (ρ_ (pos (F i))).hom).of_comp_left
            (α_ (pos (F i)) (pos (F i)) (neg (F i))).hom)).of_comp_left
              (α_ (pos (F i)) (pos (F i)) (neg (F i))).inv)).of_comp_left (ρ_ (pos (F i))).inv
    have h₂ := (((Reads.cup (G := G) (i, false)).whiskerRight [(i, true)] (Q := pos (F i)) rfl).comp
      ((((Reads.cross (G := G) (i, true) (i, true) over).whiskerLeft [(i, false)] (P := neg (F i))
        rfl).comp ((((Reads.cap (G := G) (i, true)).whiskerRight [(i, true)] (Q := pos (F i))
          rfl).of_comp_right (λ_ (pos (F i))).hom).of_comp_left
            (α_ (neg (F i)) (pos (F i)) (pos (F i))).inv)).of_comp_left
              (α_ (neg (F i)) (pos (F i)) (pos (F i))).hom)).of_comp_left (λ_ (pos (F i))).inv
    refine .of_eq h₁ h₂ ?_
    cases over
    · exact (isRibbon.rightPartialTrace_braiding_inv_self (pos (F i))).trans
        (Pivotal.leftPartialTrace_braiding_inv (pos (F i)) (neg (F i))
          (twist.app (pos (F i)))).symm
    · exact (Pivotal.rightPartialTrace_braiding_self (pos (F i)) (neg (F i))
        (twist.app (pos (F i)))).trans (Pivotal.leftPartialTrace_braiding_self (pos (F i))
          (neg (F i)) (twist.app (pos (F i))) (Pivotal.braiding_inv_comp_evaluation_of_twist
            (pos (F i)) (neg (F i)) (twist.app (pos (F i))) (twist.hom.app (neg (F i)))
              (isRibbon.1.whiskerRight_app_comp_monodromy_comp_evaluation (pos (F i)) (neg (F i)))
                (isRibbon.whiskerRight_app_comp_evaluation (pos (F i)) (neg (F i))))).symm

/-! ### Turned coupons -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entry of the dual of the row of one end. -/
theorem ends_dual_signed (a : TangleEnd I) : ends (dual (signed F a)) = [(F a.1, !a.2)] := by
  obtain ⟨i, _ | _⟩ := a <;> rfl

/-- The entries of the dual of the row of a row of ends. -/
theorem ends_dual_row (s : List (TangleEnd I)) :
    ends (dual (row F s)) = (dualEnds s).map (Prod.map F _root_.id) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [dualEnds_cons, List.map_append, ← ih]
    exact congrArg (ends (dual (row F s)) ++ ·) (ends_dual_signed a)

/-- Nested caps are read as the evaluation of a row. -/
theorem Reads.caps (s : List (TangleEnd I)) :
    Reads G (dualEnds s ++ s) (SlicedTangle.capsWord s) []
      (ε_ (row F s) ((row F s)ᘁ : Row C)) := by
  induction s with
  | nil => exact Reads.nil (G := G) (s := []) (λ_ (𝟙_ (Row C))).hom rfl
  | cons a s ih =>
    have ha : Reads G [a.flip, a] [([], Piece.cap a, [])] []
        (ε_ (signed F a) ((signed F a)ᘁ : Row C)) := by
      obtain ⟨i, _ | _⟩ := a
      · exact Reads.cap (i, false)
      · exact Reads.cap (i, true)
    have h := (((((ha.whiskerRight s (Q := row F s) rfl).of_comp_right (λ_ _).hom).of_comp_left
      (α_ _ _ _).inv).whiskerLeft (dualEnds s) (P := dual (row F s))
        ((ends_dual_row s).trans (ends_row F (dualEnds s)).symm)).of_comp_left
          (α_ _ _ _).hom).comp ih
    refine h.copy ?_ ?_ rfl
    · simp [dualEnds_cons]
    · simp [SlicedTangle.capsWord, Layer.whisker]

/-- The evaluation of two rows side by side on the other side consists of the two evaluations, one
inside the other. -/
theorem twistedEvaluation_tensor (X Y : Row C) :
    ModifiedTrace.twistedEvaluation (twist (C := C)) (X ⊗ Y : Row C) =
      (α_ X Y (dual Y ⊗ dual X)).hom ≫ X ◁ ((α_ Y (dual Y) (dual X)).inv ≫
        ModifiedTrace.twistedEvaluation twist Y ▷ dual X ≫ (λ_ (dual X)).hom) ≫
          ModifiedTrace.twistedEvaluation twist X := by
  have h := TensorCat.tensor_twistedEvaluation (isTwist (C := C) X Y)
    (ε_ X (Xᘁ : Row C)) (ε_ Y (Yᘁ : Row C))
  refine Eq.trans (b := twist.hom.app (X ⊗ Y) ▷ (dual Y ⊗ dual X) ≫
    (β_ (X ⊗ Y) (dual Y ⊗ dual X)).hom ≫ ((α_ (dual Y) (dual X) (X ⊗ Y)).hom ≫
      dual Y ◁ ((α_ (dual X) X Y).inv ≫ ε_ X (Xᘁ : Row C) ▷ Y ≫ (λ_ Y).hom)) ≫
        ε_ Y (Yᘁ : Row C)) rfl (Eq.trans ?_ (h.trans ?_))
  · monoidal
  · dsimp only [ModifiedTrace.twistedEvaluation]
    monoidal

/-- The double braiding followed by two endomorphisms, which slide through the braidings. -/
theorem monodromy_comp_tensorHom_comp {X Y Z : Row C} (a : X ⟶ X) (b : Y ⟶ Y) (e : X ⊗ Y ⟶ Z) :
    Pivotal.monodromy X Y ≫ (a ⊗ₘ b) ≫ e =
      a ▷ Y ≫ (β_ X Y).hom ≫ b ▷ X ≫ (β_ Y X).hom ≫ e := by
  simp [Pivotal.monodromy, tensorHom_def]

/-- The evaluation of an end on the other side is the evaluation of the end with the other
direction. -/
theorem Reads.cap_flip (a : TangleEnd I) : Reads G [a, a.flip] [([], Piece.cap a.flip, [])] []
    (ModifiedTrace.twistedEvaluation twist (signed F a)) := by
  obtain ⟨i, _ | _⟩ := a
  · have h := isTwist.monodromy_comp_evaluation (pos (F i)) (neg (F i))
    have e : ModifiedTrace.twistedEvaluation twist (neg (F i)) = ε_ (pos (F i)) (neg (F i)) := by
      refine Eq.trans (b := twist.hom.app (neg (F i)) ▷ pos (F i) ≫
        (β_ (neg (F i)) (pos (F i))).hom ≫ twist.hom.app (pos (F i)) ▷ neg (F i) ≫
          (β_ (pos (F i)) (neg (F i))).hom ≫ ε_ (pos (F i)) (neg (F i))) rfl ?_
      exact (monodromy_comp_tensorHom_comp (X := neg (F i)) (Y := pos (F i)) _ _ _).symm.trans h
    rw [e]
    exact Reads.cap (i, true)
  · exact Reads.cap (i, false)

/-- Nested caps of the dual row are read as the evaluation of a row on the other side. -/
theorem Reads.caps_dualEnds (s : List (TangleEnd I)) :
    Reads G (s ++ dualEnds s) (SlicedTangle.capsWord (dualEnds s)) []
      (ModifiedTrace.twistedEvaluation twist (row F s)) := by
  induction s with
  | nil =>
    have e : twist.hom.app (𝟙_ (Row C)) ▷ 𝟙_ (Row C) ≫ (β_ (𝟙_ (Row C)) (𝟙_ (Row C))).hom ≫
        (λ_ (𝟙_ (Row C))).hom = (λ_ (𝟙_ (Row C))).hom := by
      refine (congrArg (fun t : 𝟙_ (Row C) ⟶ 𝟙_ (Row C) => t ▷ 𝟙_ (Row C) ≫
        (β_ (𝟙_ (Row C)) (𝟙_ (Row C))).hom ≫ (λ_ (𝟙_ (Row C))).hom)
          (ModifiedTrace.twist_app_tensorUnit isTwist)).trans ?_
      rw [id_whiskerRight, Category.id_comp, braiding_tensorUnit_right, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, unitors_equal]
    have h := Reads.nil (G := G) (s := []) (λ_ (𝟙_ (Row C))).hom rfl
    rwa [← e] at h
  | cons a s ih =>
    have h := (((((ih.whiskerRight [a.flip] (Q := dual (signed F a))
      (ends_dual_signed a)).of_comp_right
      (λ_ _).hom).of_comp_left (α_ _ _ _).inv).whiskerLeft [a] (P := signed F a) rfl).of_comp_left
        (α_ _ _ _).hom).comp (Reads.cap_flip G a)
    rw [row, twistedEvaluation_tensor, ← Category.assoc]
    refine h.copy ?_ ?_ rfl
    · simp [dualEnds_cons]
    · rw [dualEnds_cons, capsWord_append, SlicedWord.map_whisker_map_whisker]
      simp [SlicedTangle.capsWord, dualEnds, -List.map_inj_left]

/-- The two sides of every move of framed tangles have a common reading. -/
theorem haveCommonReading_framedMove {M M' : List (SimpleTangle I K)}
    (h : FramedMove bot top M M') : M ≠ [] ∧ HaveCommonReading G M M' := by
  obtain ⟨h | h | h | h | h | h | h | h, -⟩ | h := h
  · obtain ⟨g, h, m, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_interchange G g h m⟩
  · obtain ⟨x, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_zigzag G x⟩
  · obtain ⟨x, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_zigzag' G x⟩
  · obtain ⟨z, x, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_cap G z x over⟩
  · obtain ⟨z, x, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_cup G z x over⟩
  · obtain ⟨x, y, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_cancel G x y over⟩
  · obtain ⟨x, y, z, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_triangle G x y z over⟩
  · obtain ⟨z, k, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_slide G z k over⟩
  · obtain ⟨a, over, rfl, rfl⟩ := h
    exact ⟨List.cons_ne_nil _ _, haveCommonReading_curl G a over⟩

/-- Words that are equivalent under the moves of framed tangles have equal readings. -/
theorem Reads.eq_of_wordEquivalent {s t : List (TangleEnd I)} {w w' : List (SimpleTangle I K)}
    {X Y : Row C} {f f' : X ⟶ Y} (h : WordEquivalent (FramedMove bot top) bot top s w w' t)
    (hf : Reads G s w t f) (hf' : Reads G s w' t f') : f = f' := by
  obtain ⟨h₁, h₂, h⟩ := h
  obtain ⟨h₃, hf⟩ := hf
  obtain ⟨h₄, hf'⟩ := hf'
  have e := wordHom_eq_of_locallyEquivalent (G := G) (fun _ _ => haveCommonReading_framedMove G) h
  exact (hf.trans (e ▸ hf'.symm)).eq

/-- In a braided category with duals and a natural automorphism `θ` of the identity functor, the
transposes of a morphism for the two evaluations are equal. -/
theorem transpose_eq_transpose {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) {A B : D} {f : A ⟶ B} {L R : (Bᘁ : D) ⟶ (Aᘁ : D)}
    (hL : (Bᘁ : D) ◁ f ≫ ε_ B (Bᘁ : D) = L ▷ A ≫ ε_ A (Aᘁ : D))
    (hR : f ▷ (Bᘁ : D) ≫ ModifiedTrace.twistedEvaluation θ B =
      A ◁ R ≫ ModifiedTrace.twistedEvaluation θ A) : L = R := by
  have h : f ≫ θ.hom.app B = θ.hom.app A ≫ f := θ.hom.naturality f
  refine @Pivotal.eq_of_whiskerLeft_comp_evaluation_eq D _ _ A (Aᘁ : D) (Bᘁ : D)
    (Pivotal.twistedSwap A (Aᘁ : D) (θ.app A)) L R (Eq.trans ?_ hR)
  rw [Pivotal.twistedSwap_evaluation, ModifiedTrace.twistedEvaluation, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc]
  dsimp only [Functor.id_obj, Pivotal.swapEvaluation, Iso.app_hom]
  rw [BraidedCategory.braiding_naturality_left_assoc f, hL, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A coupon turned by half a turn in one direction, or in the other direction. -/
theorem haveCommonReading_turn (k : K) :
    HaveCommonReading G (couponTurnedLeft bot top k) (couponTurnedRight bot top k) := by
  have hA := (ends_dual_row (F := F) (bot k)).trans (ends_row F (dualEnds (bot k))).symm
  have hB := (ends_dual_row (F := F) (top k)).trans (ends_row F (dualEnds (top k))).symm
  have hL := ((Reads.wordHom (G := G) (isPath_couponTurnedLeft k)).of_comp_left
    (rebracket hB)).of_comp_right (rebracket hA.symm)
  have hR := ((Reads.wordHom (G := G) (isPath_couponTurnedRight k)).of_comp_left
    (rebracket hB)).of_comp_right (rebracket hA.symm)
  refine .of_eq hL hR (transpose_eq_transpose twist (f := G k) ?_ ?_)
  · have h₁ := ((Reads.node (G := G) k).whiskerLeft (dualEnds (top k)) (P := dual (row F (top k)))
      hB).comp (Reads.caps G (top k))
    have h₂ := (hL.whiskerRight (bot k) (Q := row F (bot k)) rfl).comp (Reads.caps G (bot k))
    refine Reads.eq_of_wordEquivalent G (wordEquivalent_turn_coupon k) (h₁.copy rfl ?_ rfl) h₂
    simp [Layer.whisker]
  · have h₁ := ((Reads.node (G := G) k).whiskerRight (dualEnds (top k)) (Q := dual (row F (top k)))
      hB).comp (Reads.caps_dualEnds G (top k))
    have h₂ := (hR.whiskerLeft (bot k) (P := row F (bot k)) rfl).comp
      (Reads.caps_dualEnds G (bot k))
    exact Reads.eq_of_wordEquivalent G (wordEquivalent_turn_coupon_right k) h₁ h₂

/-- **Isotopic sliced diagrams are read as the same morphism** of the category of coloured ribbon
graphs. -/
theorem wordHom_eq_of_isotopic {s t : List (TangleEnd I)} {T T' : SlicedTangle bot top s t}
    (h : T.Isotopic T') : wordHom F G T.1 T.2 = wordHom F G T'.1 T'.2 := by
  refine wordHom_eq_of_locallyEquivalent (R := IsotopyMove bot top) ?_ h
  rintro M M' (h | ⟨z, k, over, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
  · exact haveCommonReading_framedMove G h
  · exact ⟨List.cons_ne_nil _ _, haveCommonReading_slide G z k over⟩
  · exact ⟨by simp [couponTurnedLeft], haveCommonReading_turn G k⟩

end Published3.GraphReading
