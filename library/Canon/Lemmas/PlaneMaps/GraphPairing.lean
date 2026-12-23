/-
The ends of the strands of graphs on the sphere as letters with cups and caps.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Sphere
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.GraphStrands
import Canon.Lemmas.PlaneMaps.Turned

/-!
# The letters of the parts of graphs

In the monoidal category of the parts of graphs on the sphere the lowest and the highest points of
the strands are the coevaluations and the evaluations of their ends.  The class of a drawing is
computed layer by layer, and on the sphere a strand may be closed on either side.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.graphPairing`: the coevaluations and the evaluations.
* `CategoryTheory.PivotalCategoryB.GraphParts.wordPart`: a part of a drawing as a morphism between
  the products of its ends.
* `CategoryTheory.PivotalCategoryB.layersValue_pieceValue`: the value of a drawing is its class.
* `CategoryTheory.PivotalCategoryB.graphPairing_isSpherical`: closing on either side.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets

universe w t v u

namespace BordismPresentation.StringNets

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- A value with its second leg bent down, closed on the right. -/
theorem closeRight_eq {a a' : ι} (v : listObj o [] ⟶ listObj o [a, a'])
    (c : listObj o [a, a'] ⟶ listObj o []) (c' : listObj o [a', a] ⟶ listObj o [])
    (hz : inWord (L := [a']) (L' := [a', a, a']) [a'] [] rfl rfl v ≫
      inWord (L' := [a']) [] [a'] rfl rfl c' = 𝟙 _) (p : listObj o [] ⟶ listObj o [a, a']) :
    v ≫ inWord (X := [a]) (Y := [a]) [] [a'] rfl rfl
      (inWord (L' := [a, a', a]) [] [a] rfl rfl p ≫ inWord [a] [] rfl rfl c') ≫ c = p ≫ c := by
  have h := congrArg (· ≫ inWord (L := [a, a', a, a']) (L' := [a, a']) [a] [a'] rfl rfl c' ≫ c)
    (inWord_exchange_values (L := [a, a', a, a']) rfl rfl rfl rfl p v)
  have h' := inWord_lift (L := [a, a']) (L₁ := [a, a', a, a']) (L' := [a, a']) [a] [] hz
    (P := [a, a']) (Q := []) (P' := [a]) (Q' := [a']) rfl rfl rfl rfl rfl rfl rfl rfl
  simp only [Category.assoc] at h
  rw [inWord_of_comp, inWord_nest, inWord_nest, Category.assoc]
  refine h.symm.trans ?_
  rw [reassoc_of% h']
  simp

/-- A value with its second leg bent down, closed on the left. -/
theorem closeLeft_eq {a a' : ι} (u : listObj o [] ⟶ listObj o [a', a])
    (c : listObj o [a', a] ⟶ listObj o []) (p : listObj o [] ⟶ listObj o [a, a']) :
    u ≫ inWord (X := [a]) (Y := [a]) [a'] [] rfl rfl
      (inWord (L' := [a, a', a]) [] [a] rfl rfl p ≫ inWord [a] [] rfl rfl c) ≫ c =
    u ≫ inWord (L' := [a', a, a', a]) [a'] [a] rfl rfl p ≫ inWord [] [a', a] rfl rfl c ≫ c := by
  have h := inWord_swap (L := [a', a, a', a]) (L₁ := [a', a]) (L' := []) (X := [a', a]) (Y := [])
    (X' := [a', a]) (Y' := []) [] [] [] (U₂ := []) (W₁ := [a', a]) rfl rfl rfl rfl rfl rfl c c
  have e : ∀ h h', inWord (o := o) (L := [a', a]) (L' := []) (X := [a', a]) (Y := []) [] [] h h' c =
      c := by
    intro h h'
    rw [inWord_whole]
    simp
  simp only [List.nil_append, List.append_nil, List.cons_append, e] at h
  rw [inWord_of_comp, inWord_nest, inWord_nest, Category.assoc]
  exact congrArg (fun t => u ≫ _ ≫ t) h.symm

end BordismPresentation.StringNets

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {L : Type t} {obj : L → C} {X : Type w} (K : X → SignedCoupon obj)

namespace GraphParts

/-- A row of ends. -/
abbrev row (a : List (L × Bool)) : GraphParts K :=
  (part K).obj (drawingRow K a)

/-- The product of the ends of a row is the row. -/
theorem listObj_strand : ∀ a : List (L × Bool), listObj (strand K) a = row K a
  | [] => rfl
  | e :: a => congrArg (strand K e ⊗ ·) (listObj_strand a)

/-- The product of the ends of two rows side by side. -/
theorem listObj_append (a b : List (L × Bool)) :
    listObj (strand K) (a ++ b) = listObj (strand K) a ⊗ listObj (strand K) b := by
  rw [listObj_strand, listObj_strand, listObj_strand]
  rfl

theorem appIso_strand (a b : List (L × Bool)) :
    appIso (strand K) a b = eqToIso (listObj_append K a b) := by
  ext
  induction a with
  | nil => rfl
  | cons e a ih =>
    rw [appIso_cons_hom, ih]
    simp only [eqToIso.hom, whiskerLeft_eqToHom]
    exact eqToHom_trans _ (rfl : strand K e ⊗ (listObj (strand K) a ⊗ listObj (strand K) b) =
      (strand K e ⊗ listObj (strand K) a) ⊗ listObj (strand K) b)

/-- A part of a drawing as a morphism between the products of its ends. -/
def wordPart {a b : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K b) :
    listObj (strand K) a ⟶ listObj (strand K) b :=
  eqToHom (listObj_strand K a) ≫ (part K).map d ≫ eqToHom (listObj_strand K b).symm

/-- Vertical strands. -/
theorem wordPart_id (a : List (L × Bool)) : wordPart K (𝟙 (drawingRow K a)) = 𝟙 _ := by
  simp [wordPart]

/-- Two parts above each other. -/
theorem wordPart_comp {a b c : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K b)
    (e : drawingRow K b ⟶ drawingRow K c) : wordPart K (d ≫ e) = wordPart K d ≫ wordPart K e := by
  simp [wordPart]

/-- A part with vertical strands on its left. -/
theorem wordPart_leftStrands (p : List (L × Bool)) {a b : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K b) (h : p ++ a = p ++ (a ++ []))
    (h' : p ++ b = p ++ (b ++ [])) :
    wordPart K (a := p ++ a) (b := p ++ b) ((leftStrands p).map d) =
      inWord p [] h h' (wordPart K d) := by
  have h : (part K).map ((leftStrands p).map d) = row K p ◁ (part K).map d := rfl
  have hw : ∀ {P P' A B : GraphParts K} (hP : P = P') (f : A ⟶ B),
      P ◁ f = eqToHom (by rw [hP]) ≫ P' ◁ f ≫ eqToHom (by rw [hP]) := by
    rintro P _ A B rfl f
    simp
  simp only [wordPart, inWord, onRight, onLeft_nil, appIso_strand, castIso, Category.assoc,
    eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, MonoidalCategory.whiskerLeft_comp,
    eqToHom_trans, eqToHom_trans_assoc]
  rw [hw (listObj_strand K p)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact congrArg (fun t => _ ≫ t ≫ _) h

/-- A part with vertical strands on its right. -/
theorem wordPart_rightStrands (q : List (L × Bool)) {a b : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K b) :
    wordPart K (a := a ++ q) (b := b ++ q) ((rightStrands q).map d) =
      inWord [] q rfl rfl (wordPart K d) := by
  have h : (part K).map ((rightStrands q).map d) = (part K).map d ▷ row K q := rfl
  have hw : ∀ {P P' A B : GraphParts K} (hP : P = P') (f : A ⟶ B),
      f ▷ P = eqToHom (by rw [hP]) ≫ f ▷ P' ≫ eqToHom (by rw [hP]) := by
    rintro P _ A B rfl f
    simp
  simp only [wordPart, inWord, onRight_nil, onLeft, appIso_strand, castIso, Category.assoc,
    eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, comp_whiskerRight, eqToHom_trans,
    eqToHom_trans_assoc]
  rw [hw (listObj_strand K q)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact congrArg (fun t => _ ≫ t ≫ _) h

/-- A part between vertical strands. -/
theorem wordPart_strands (p q : List (L × Bool)) {a b : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K b) :
    wordPart K (a := p ++ (a ++ q)) (b := p ++ (b ++ q))
      ((leftStrands p).map ((rightStrands q).map d)) = inWord p q rfl rfl (wordPart K d) := by
  refine (wordPart_leftStrands K p (a := a ++ q) (b := b ++ q) ((rightStrands q).map d)
    (by simp) (by simp)).trans ((congrArg (inWord p [] _ _) (wordPart_rightStrands K q d)).trans ?_)
  rw [inWord_nest]
  exact eq_of_heq (inWord_heq _ _ rfl rfl (List.append_nil p) (List.append_nil q) _ _ _ _ _)

/-- Every morphism between products of ends is a part of a drawing. -/
theorem exists_wordPart {K : X → SignedCoupon obj} {a b : List (L × Bool)}
    (f : listObj (strand K) a ⟶ listObj (strand K) b) :
    ∃ d : drawingRow K a ⟶ drawingRow K b, wordPart K d = f := by
  obtain ⟨d, hd⟩ : ∃ d : drawingRow K a ⟶ drawingRow K b, (part K).map d =
      eqToHom (listObj_strand K a).symm ≫ f ≫ eqToHom (listObj_strand K b) :=
    Quotient.exists_rep _
  exact ⟨d, by simp [wordPart, hd]⟩

/-- Two parts that may replace each other by a move. -/
theorem wordPart_congr {K : X → SignedCoupon obj} {a b : List (L × Bool)}
    {d d' : drawingRow K a ⟶ drawingRow K b}
    (h : ∀ D D', DifferBy K D D' d d' → SphereMove K D D') : wordPart K d = wordPart K d' := by
  have h' : (part K).map d = (part K).map d' :=
    _root_.Quotient.sound (s := partSetoid K a b) fun D D' hD => Quot.sound (h D D' hD)
  rw [wordPart, h', wordPart]

/-- The graph of a drawing. -/
theorem graph_wordPart (D : drawingRow K [] ⟶ drawingRow K []) :
    graph (wordPart K D) = Quot.mk (SphereMove K) D := by
  have h : wordPart K D = (part K).map D :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [h]
  rfl

/-- A piece alone as a morphism between the products of its ends. -/
def pieceValue (x : DrawingPiece obj X) :
    listObj (strand K) (pieceDom K x) ⟶ listObj (strand K) (pieceCod K x) :=
  wordPart K (drawingLayer K [] x [] _ _ (List.append_nil _) (List.append_nil _))

end GraphParts

open GraphParts

/-- The lowest and the highest points of the strands as coevaluations and evaluations. -/
def graphPairing : LetterPairing (strand K) (oppositeEnd (L := L)) where
  flip_flip l := by simp [oppositeEnd]
  unit l := wordPart K (cupLeft K l.1 l.2)
  counit l := wordPart K (capRight K l.1 l.2)
  zig := by
    rintro ⟨x, b⟩
    refine Eq.trans ?_ ((wordPart_comp K (a := [(x, b)]) (b := [(x, b), (x, !b), (x, b)])
      (c := [(x, b)]) _ _).symm.trans ((wordPart_congr (a := [(x, b)]) (b := [(x, b)])
        fun D D' h => .inr (.inr (.inl ⟨x, b, h⟩))).trans (wordPart_id K _)))
    exact congrArg₂ (· ≫ ·) (wordPart_leftStrands K [(x, b)] (cupLeft K x b) rfl rfl).symm
      (wordPart_rightStrands K [(x, b)] (capRight K x b)).symm
  zag := by
    rintro ⟨x, b⟩
    refine Eq.trans ?_ ((wordPart_comp K (a := [(x, !b)]) (b := [(x, !b), (x, !!b), (x, !b)])
      (c := [(x, !b)]) _ _).symm.trans ((wordPart_congr (a := [(x, !b)]) (b := [(x, !b)])
        fun D D' h => .inr (.inl ⟨x, !b, h⟩)).trans (wordPart_id K _)))
    cases b
    · exact congrArg₂ (· ≫ ·) (wordPart_rightStrands K [(x, true)] (cupLeft K x false)).symm
        (wordPart_leftStrands K [(x, true)] (capRight K x false) rfl rfl).symm
    · exact congrArg₂ (· ≫ ·) (wordPart_rightStrands K [(x, false)] (cupLeft K x true)).symm
        (wordPart_leftStrands K [(x, false)] (capRight K x true) rfl rfl).symm

/-- The turning points have the values of the pairing. -/
theorem hasTurnValues_pieceValue : HasTurnValues (graphPairing K) (pieceValue K) :=
  fun _ => ⟨fun _ => rfl, rfl, rfl⟩

/-- The class of a layer. -/
theorem wordPart_layer (p : List (L × Bool)) (x : DrawingPiece obj X) (q : List (L × Bool)) :
    wordPart K (drawingLayer K p x q _ _ rfl rfl) = inWord p q rfl rfl (pieceValue K x) := by
  have h : ∀ {p' : List (L × Bool)} (_ : p = p')
      (ha : p' ++ (pieceDom K x ++ q) = p ++ (pieceDom K x ++ q))
      (hb : p' ++ (pieceCod K x ++ q) = p ++ (pieceCod K x ++ q)),
      drawingLayer K p x q _ _ rfl rfl = drawingLayer K p' x q _ _ ha hb := by
    rintro _ rfl _ _
    rfl
  rw [h (List.append_nil p).symm (by simp) (by simp)]
  exact wordPart_strands K p q (drawingLayer K [] x [] _ _ (List.append_nil _) (List.append_nil _))

/-- **The value of a drawing**, layer by layer, is its class. -/
theorem layersValue_pieceValue {a b : Drawings K} (d : a ⟶ b) :
    layersValue (pieceValue K) d = wordPart K d := by
  induction d with
  | nil => exact (wordPart_id K _).symm
  | cons d l ih =>
    obtain ⟨⟨p, x, q⟩, rfl, rfl⟩ := l
    exact (congrArg₂ (· ≫ ·) ih (wordPart_layer K p x q).symm).trans (wordPart_comp K _ _).symm

/-- A part from a strand to itself is closed on either side. -/
theorem GraphParts.graph_close (x : L) (b : Bool)
    (f : listObj (strand K) [(x, b)] ⟶ listObj (strand K) [(x, b)]) :
    graph (wordPart K (cupRight K x b) ≫
        inWord (X := [(x, b)]) (Y := [(x, b)]) [] [(x, !b)] rfl rfl f ≫
          wordPart K (capRight K x b)) =
      graph (wordPart K (cupLeft K x b) ≫
        inWord (X := [(x, b)]) (Y := [(x, b)]) [(x, !b)] [] rfl rfl f ≫
          wordPart K (capLeft K x b)) := by
  have hc : ∀ {a b c e : List (L × Bool)} (f : drawingRow K a ⟶ drawingRow K b)
      (g : drawingRow K b ⟶ drawingRow K c) (h : drawingRow K c ⟶ drawingRow K e),
      wordPart K (f ≫ g ≫ h) = wordPart K f ≫ wordPart K g ≫ wordPart K h := by
    intro a b c e f g h
    rw [wordPart_comp, wordPart_comp]
  obtain ⟨d, rfl⟩ := exists_wordPart f
  have h : SphereMove K (closeRight K x b d) (closeLeft K x b d) :=
    .inr (.inr (.inr (.inr ⟨x, b, d, rfl, rfl⟩)))
  refine Eq.trans ?_ (((graph_wordPart K _).trans
    ((Quot.sound h).trans (graph_wordPart K _).symm)).trans ?_)
  · refine congrArg graph (Eq.trans ?_ (hc (a := []) (b := [(x, b), (x, !b)])
      (c := [(x, b), (x, !b)]) (e := []) _ _ _).symm)
    exact congrArg (fun t => _ ≫ t ≫ _) (wordPart_rightStrands K [(x, !b)] d).symm
  · refine congrArg graph ((hc (a := []) (b := [(x, !b), (x, b)]) (c := [(x, !b), (x, b)])
      (e := []) _ _ _).trans ?_)
    exact congrArg (fun t => _ ≫ t ≫ _) (wordPart_leftStrands K [(x, !b)] d _ _)

/-- **On the sphere** a strand is closed on either side. -/
theorem graphPairing_isSpherical : (graphPairing K).IsSpherical (graph (K := K)) := by
  rintro ⟨x, b⟩ p h
  rw [LetterPairing.turn_singleton_comp]
  cases b
  · rw [← closeRight_eq (a := (x, false)) (a' := (x, true)) ((graphPairing K).unit (x, true))
      ((graphPairing K).counit (x, false)) ((graphPairing K).counit (x, true))
      ((graphPairing K).zig (x, true)) p]
    refine (graph_close K x false _).trans ((congrArg graph (closeLeft_eq (a := (x, false))
      (a' := (x, true)) ((graphPairing K).unit (x, false)) ((graphPairing K).counit (x, true))
        p)).trans ?_)
    simp only [castIso_refl, Iso.refl_hom, Category.assoc]
    rfl
  · rw [← closeRight_eq (a := (x, true)) (a' := (x, false)) ((graphPairing K).unit (x, false))
      ((graphPairing K).counit (x, true)) ((graphPairing K).counit (x, false))
      ((graphPairing K).zig (x, false)) p]
    refine (graph_close K x true _).trans ((congrArg graph (closeLeft_eq (a := (x, true))
      (a' := (x, false)) ((graphPairing K).unit (x, true)) ((graphPairing K).counit (x, false))
        p)).trans ?_)
    simp only [castIso_refl, Iso.refl_hom, Category.assoc]
    rfl

end CategoryTheory.PivotalCategoryB
