/-
The category of sliced ribbon graphs is read in the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.GraphReadingMoves
import Canon.Lemmas.Links3.Tangle.RibbonGraphRibbon

/-!
# Reading the morphisms of the category of sliced ribbon graphs

Isotopic sliced diagrams have the same reading, so that every morphism of the category
`RibbonGraphCat` of sliced ribbon graphs is read as a morphism of the category
`RibbonDiagramB.Row C`.  The braidings, the duality morphisms and the twists of the first category
are read as those of the second one.
-/

universe v u w w'

namespace Published3.GraphReading

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonDiagramB.Row Diagram.Layered

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {F : I → C} {bot top : K → List (TangleEnd I)}
  (G : ∀ k, row F (bot k) ⟶ row F (top k))

attribute [local instance] pairing

/-- The crossings of rows with the same ends agree. -/
theorem agree_crossHom {X X' Y Y' : Row C} (hX : ends X = ends X') (hY : ends Y = ends Y')
    (over : Bool) : Agree (crossHom X Y over) (crossHom X' Y' over) := by
  refine ⟨rebracket hX ⊗ₘ rebracket hY, rebracket hY ⊗ₘ rebracket hX, inferInstance, inferInstance,
    ?_⟩
  cases over
  · exact (@BraidedCategory.braiding_naturality (Row C) _ _ (reverseBraiding (Row C)) _ _ _ _
      (rebracket hX) (rebracket hY)).symm
  · exact (BraidedCategory.braiding_naturality (rebracket hX) (rebracket hY)).symm

/-- The empty row crosses a row. -/
theorem crossHom_unit_left (X : Row C) (over : Bool) :
    crossHom (𝟙_ (Row C)) X over = (λ_ X).hom ≫ (ρ_ X).inv := by
  cases over
  · exact @braiding_tensorUnit_left (Row C) _ _ (reverseBraiding (Row C)) X
  · exact braiding_tensorUnit_left X

/-- The crossing of two bundles of strands is read as the crossing of the two rows. -/
theorem Reads.crossing (over : Bool) (s t : List (TangleEnd I)) :
    Reads G (s ++ t) (SlicedTangle.crossingWord over s t) (t ++ s)
      (crossHom (row F s) (row F t) over) := by
  induction s with
  | nil =>
    have h := Reads.nil (G := G) (s := t) ((λ_ (row F t)).hom ≫ (ρ_ (row F t)).inv) (ends_row F t)
    rw [← crossHom_unit_left (row F t) over] at h
    exact h.copy rfl rfl (List.append_nil t).symm
  | cons a s ih =>
    have h₁ := ih.whiskerLeft [a] (P := signed F a) rfl
    have h₂ := (Reads.pass G a over t).whiskerRight s (Q := row F s) rfl
    have h := ((h₁.comp ((h₂.of_comp_left (α_ _ _ _).inv).copy rfl rfl rfl)).of_comp_left
      (α_ _ _ _).hom).of_comp_right (α_ _ _ _).hom
    refine (h.copy rfl rfl ?_).agree ?_
    · simp
    · simp only [row, crossHom_tensor_left, Category.assoc]
      exact .refl _

attribute [local instance] rightRigid

/-- Nested cups are read as the coevaluation of a row. -/
theorem Reads.cups (s : List (TangleEnd I)) :
    Reads G [] (SlicedTangle.cupsWord s) (s ++ dualEnds s) (η_ (row F s) ((row F s)ᘁ : Row C)) := by
  induction s with
  | nil => exact Reads.nil (G := G) (s := []) (λ_ (𝟙_ (Row C))).inv rfl
  | cons a s ih =>
    have ha : Reads G [] [([], Piece.cup a, [])] [a, a.flip]
        (η_ (signed F a) ((signed F a)ᘁ : Row C)) := by
      obtain ⟨i, _ | _⟩ := a
      · exact Reads.cup (i, false)
      · exact Reads.cup (i, true)
    have h := ha.comp (((((ih.whiskerLeft [a] (P := signed F a) rfl).of_comp_right
      (α_ _ _ _).inv).of_comp_left (ρ_ _).inv).whiskerRight [a.flip] (Q := dual (signed F a))
        (ends_dual_signed a)).of_comp_right (α_ _ _ _).hom)
    refine h.copy rfl ?_ ?_
    · simp [SlicedTangle.cupsWord, SlicedWord.map_whisker_map_whisker, -List.map_map]
    · simp [dualEnds_cons]

variable {X Y Z X' Y' : RibbonGraphCat bot top} {P Q R P' Q' : Row C}

/-- The morphism that a sliced ribbon graph is read as. -/
noncomputable def reading (f : X ⟶ Y) : row F X.ends ⟶ row F Y.ends :=
  Quotient.lift (s := RibbonGraphCat.isotopy bot top X.ends Y.ends)
    (fun T => GraphReading.wordHom F G T.1 T.2) (fun _ _ h => wordHom_eq_of_isotopic G h) f

/-- The sliced ribbon graph `f` is read as the morphism `g`, up to the brackets of the rows. -/
def ReadsHom (f : X ⟶ Y) (g : P ⟶ Q) : Prop :=
  Agree g (reading G f)

namespace ReadsHom

variable {G}

theorem homMk {T : SlicedTangle bot top X.ends Y.ends} {g : P ⟶ Q}
    (h : Reads G X.ends T.1 Y.ends g) : ReadsHom G (RibbonGraphCat.homMk T) g :=
  h.choose_spec

theorem reads {T : SlicedTangle bot top X.ends Y.ends} {g : P ⟶ Q}
    (h : ReadsHom G (RibbonGraphCat.homMk T) g) : Reads G X.ends T.1 Y.ends g :=
  ⟨T.2, h⟩

/-- Two readings of a ribbon graph between the same rows are equal. -/
theorem eq {f : X ⟶ Y} {g g' : P ⟶ Q} (h : ReadsHom G f g) (h' : ReadsHom G f g') : g = g' :=
  (Agree.trans h (Agree.symm h')).eq

theorem agree {f : X ⟶ Y} {g : P ⟶ Q} {g' : P' ⟶ Q'} (h : ReadsHom G f g) (h' : Agree g' g) :
    ReadsHom G f g' :=
  h'.trans h

/-- Vertical strands are read as a rebracketing. -/
theorem strands (h : X.ends = Y.ends) (g : P ⟶ Q) [IsRebracketing g]
    (hP : ends P = X.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (RibbonGraphCat.strands h).hom g :=
  homMk ((Reads.nil g hP).copy rfl rfl h)

/-- A stack of two ribbon graphs is read as the composite. -/
theorem comp {f : X ⟶ Y} {f' : Y ⟶ Z} {g : P ⟶ Q} {g' : Q ⟶ R} (h : ReadsHom G f g)
    (h' : ReadsHom G f' g') : ReadsHom G (f ≫ f') (g ≫ g') := by
  obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
  obtain ⟨T', rfl⟩ := RibbonGraphCat.homMk_surjective f'
  exact homMk (h.reads.comp h'.reads)

theorem ends_eq {f : X ⟶ Y} {g : P ⟶ Q} (h : ReadsHom G f g) :
    ends P = X.ends.map (Prod.map F _root_.id) := by
  obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
  exact h.reads.ends_eq

theorem ends_eq' {f : X ⟶ Y} {g : P ⟶ Q} (h : ReadsHom G f g) :
    ends Q = Y.ends.map (Prod.map F _root_.id) := by
  obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
  exact h.reads.ends_eq'

theorem whiskerLeft {f : X ⟶ Y} {g : P ⟶ Q} (h : ReadsHom G f g) {Z : RibbonGraphCat bot top}
    (hR : ends R = Z.ends.map (Prod.map F _root_.id)) : ReadsHom G (Z ◁ f) (R ◁ g) := by
  obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
  exact homMk (h.reads.whiskerLeft Z.ends (hR.trans (ends_row F Z.ends).symm))

theorem whiskerRight {f : X ⟶ Y} {g : P ⟶ Q} (h : ReadsHom G f g) {Z : RibbonGraphCat bot top}
    (hR : ends R = Z.ends.map (Prod.map F _root_.id)) : ReadsHom G (f ▷ Z) (g ▷ R) := by
  obtain ⟨T, rfl⟩ := RibbonGraphCat.homMk_surjective f
  exact homMk (h.reads.whiskerRight Z.ends (hR.trans (ends_row F Z.ends).symm))

/-- Two ribbon graphs side by side are read as the tensor product. -/
theorem tensor {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : P ⟶ Q} {g' : P' ⟶ Q'} (h : ReadsHom G f g)
    (h' : ReadsHom G f' g') : ReadsHom G (f ⊗ₘ f') (g ⊗ₘ g') := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  exact (h.whiskerRight h'.ends_eq).comp (h'.whiskerLeft h.ends_eq')

/-- The braiding is read as the braiding. -/
theorem braiding_hom (hP : ends P = X.ends.map (Prod.map F _root_.id))
    (hQ : ends Q = Y.ends.map (Prod.map F _root_.id)) : ReadsHom G (β_ X Y).hom (β_ P Q).hom :=
  (homMk (Reads.crossing G true X.ends Y.ends)).agree (agree_crossHom
    (hP.trans (ends_row F X.ends).symm) (hQ.trans (ends_row F Y.ends).symm) true)

/-- The inverse braiding is read as the inverse braiding. -/
theorem braiding_inv (hP : ends P = X.ends.map (Prod.map F _root_.id))
    (hQ : ends Q = Y.ends.map (Prod.map F _root_.id)) : ReadsHom G (β_ X Y).inv (β_ P Q).inv :=
  (homMk (Reads.crossing G false Y.ends X.ends)).agree (agree_crossHom
    (hQ.trans (ends_row F Y.ends).symm) (hP.trans (ends_row F X.ends).symm) false)

/-- The coevaluation of a row is read as the coevaluation. -/
theorem coevaluation (X : RibbonGraphCat bot top) :
    ReadsHom G (η_ X Xᘁ) (η_ (row F X.ends) ((row F X.ends)ᘁ : Row C)) :=
  homMk (Reads.cups G X.ends)

/-- The evaluation of a row on the other side is read as the evaluation on the other side. -/
theorem evaluationDual (X : RibbonGraphCat bot top) :
    ReadsHom G (RibbonGraphCat.exactPairingDual X).evaluation'
      (ModifiedTrace.twistedEvaluation twist (row F X.ends)) :=
  homMk (T := (SlicedTangle.nestedCaps (dualEnds X.ends)).copy
    (congrArg (· ++ dualEnds X.ends) (dualEnds_dualEnds X.ends)) rfl) (Reads.caps_dualEnds G X.ends)

/-- The entries of the row of two rows side by side. -/
theorem ends_tensor_eq (hP : ends P = X.ends.map (Prod.map F _root_.id))
    (hQ : ends Q = Y.ends.map (Prod.map F _root_.id)) :
    ends (P ⊗ Q : Row C) = (X ⊗ Y).ends.map (Prod.map F _root_.id) :=
  (congrArg₂ (· ++ ·) hP hQ).trans List.map_append.symm

theorem associator_hom (hP : ends P = X.ends.map (Prod.map F _root_.id))
    (hQ : ends Q = Y.ends.map (Prod.map F _root_.id))
    (hR : ends R = Z.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (α_ X Y Z).hom (α_ P Q R).hom :=
  strands _ _ (ends_tensor_eq (ends_tensor_eq hP hQ) hR)

theorem associator_inv (hP : ends P = X.ends.map (Prod.map F _root_.id))
    (hQ : ends Q = Y.ends.map (Prod.map F _root_.id))
    (hR : ends R = Z.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (α_ X Y Z).inv (α_ P Q R).inv :=
  strands (X := X ⊗ Y ⊗ Z) (List.append_assoc _ _ _).symm _
    (ends_tensor_eq hP (ends_tensor_eq hQ hR))

theorem rightUnitor_hom (hP : ends P = X.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (ρ_ X).hom (ρ_ P).hom :=
  strands (X := X ⊗ 𝟙_ _) (List.append_nil _) _ (ends_tensor_eq hP rfl)

theorem rightUnitor_inv (hP : ends P = X.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (ρ_ X).inv (ρ_ P).inv :=
  strands (Y := X ⊗ 𝟙_ _) (List.append_nil _).symm _ hP

/-- The twist of a row is read as the twist. -/
theorem twistHom (hP : ends P = X.ends.map (Prod.map F _root_.id)) :
    ReadsHom G (RibbonGraphCat.twistHom X) (twist.hom.app P) := by
  have hX := ends_row F X.ends
  have hd : ends (dual (row F X.ends)) = (Xᘁ : RibbonGraphCat bot top).ends.map _ :=
    ends_dual_row (F := F) X.ends
  have h := (rightUnitor_inv (G := G) hX).comp (((coevaluation X).whiskerLeft hX).comp
    ((associator_inv hX hX hd).comp (((braiding_hom hX hX).whiskerRight hd).comp
      ((associator_hom hX hX hd).comp (((evaluationDual X).whiskerLeft hX).comp
        (rightUnitor_hom hX))))))
  have e := Pivotal.rightPartialTrace_braiding_self (row F X.ends) ((row F X.ends)ᘁ : Row C)
    (twist.app (row F X.ends))
  have hr : ends P = ends (row F X.ends) := hP.trans hX.symm
  exact h.agree (Agree.trans ⟨rebracket hr, rebracket hr, inferInstance, inferInstance,
    (twist.hom.naturality (rebracket hr)).symm⟩ (.of_eq e.symm))

/-- The inverse of a ribbon graph is read as the inverse of its reading. -/
theorem inv {f : X ⟶ Y} {f' : Y ⟶ X} {g : P ⟶ Q} {g' : Q ⟶ P} (h : ReadsHom G f g)
    (hf : f ≫ f' = 𝟙 X) (hg : g' ≫ g = 𝟙 Q) : ReadsHom G f' g' := by
  have e : reading G f ≫ reading G f' = 𝟙 (row F X.ends) := by
    refine (comp (G := G) (f := f) (f' := f') (.refl _) (.refl _)).eq ?_
    rw [hf]
    exact strands (X := X) rfl (𝟙 (row F X.ends)) (ends_row F X.ends)
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨b, a, hb, ha, ?_⟩
  calc g' ≫ a = g' ≫ (a ≫ reading G f) ≫ reading G f' := by simp [e]
    _ = b ≫ reading G f' := by rw [← h, Category.assoc, ← Category.assoc, hg, Category.id_comp]

end ReadsHom

end Published3.GraphReading
