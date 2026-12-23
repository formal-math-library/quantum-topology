/-
The morphism of a drawing between the products of its ends.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerThread
import Canon.Lemmas.PlaneMaps.LayerPicture
import Canon.Lemmas.PlaneMaps.VertexTurn

/-!
# The morphism of a drawing, layer by layer

The morphism that a drawing denotes in a pivotal category goes from the object of the row at its
bottom to that of the row at its top.  Read between the products of the objects at the single ends,
with the unit object at the end, it is computed layer by layer: a piece acts inside the word of the
ends.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.denoteWord`: the morphism of a drawing between the products of
  its ends.
* `CategoryTheory.PivotalCategoryB.denoteWord_layer`: a layer is a piece inside a word.
* `CategoryTheory.PivotalCategoryB.layersValue_denotePiece`: the morphism of a drawing, layer by
  layer.
* `CategoryTheory.PivotalCategoryB.drawingPairing`: the coevaluations and the evaluations of the ends.
-/

open CategoryTheory MonoidalCategory StringDiagram Autonomous BordismPresentation.StringNets

universe w t v u

namespace CategoryTheory.PivotalCategoryB

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem single_append (A : C) {B B' : C} (g : B ⟶ B') :
    A ◁ g ≫ 𝟙 _ ≫ 𝟙 _ = (A ◁ (λ_ B).inv ≫ (α_ A (𝟙_ C) B).inv) ≫ ((ρ_ A).hom ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def]
  monoidal

private theorem cons_append (D : C) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    D ◁ (f ⊗ₘ g) ≫ (α_ D A' B').inv = (α_ D A B).inv ≫ (D ◁ f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  monoidal

end Objects

section Drawing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w}

/-- The object of two rows side by side, with the units at the ends of the products. -/
theorem wordIso_append : ∀ a b : List (L × Bool),
    (wordIso obj (a ++ b)).hom ≫ eqToHom (congrArg rowObj (List.map_append (f := signedEnd obj))) ≫
        (rowAppend (endRow obj a) (endRow obj b)).hom =
      (appIso (signedEnd obj) a b).hom ≫ ((wordIso obj a).hom ⊗ₘ (wordIso obj b).hom)
  | [], b => by
    change (wordIso obj b).hom ≫ 𝟙 _ ≫ (λ_ _).inv =
      (λ_ _).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (wordIso obj b).hom)
    simp
  | [e], [] => by
    change (ρ_ (signedEnd obj e)).hom ≫ 𝟙 _ ≫ (ρ_ (signedEnd obj e)).inv =
      (signedEnd obj e ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) ≫
        ((ρ_ (signedEnd obj e)).hom ⊗ₘ 𝟙 (𝟙_ C))
    monoidal
  | [e], e' :: b => single_append (signedEnd obj e) (wordIso obj (e' :: b)).hom
  | e :: e' :: a, b => by
    have h : ∀ {v w : List C} (h : signedEnd obj e' :: v = signedEnd obj e' :: w),
        eqToHom (congrArg rowObj (congrArg (signedEnd obj e :: ·) h)) =
          signedEnd obj e ◁ eqToHom (congrArg rowObj h) := by
      intro v w h
      cases h
      exact (whiskerLeft_id _ _).symm
    refine (congrArg (fun t => _ ≫ t ≫ _)
      (h (List.map_append (f := signedEnd obj) (l₁ := e' :: a) (l₂ := b)))).trans ?_
    refine Eq.trans ?_ ((congrArg (signedEnd obj e ◁ (appIso (signedEnd obj) (e' :: a) b).hom ≫ ·)
      (cons_append (signedEnd obj e) (wordIso obj (e' :: a)).hom (wordIso obj b).hom)).trans
        (Category.assoc _ _ _).symm)
    rw [← whiskerLeft_comp_assoc, ← wordIso_append (e' :: a) b]
    change signedEnd obj e ◁ (wordIso obj ((e' :: a) ++ b)).hom ≫ signedEnd obj e ◁ _ ≫
        signedEnd obj e ◁ (rowAppend (endRow obj (e' :: a)) (endRow obj b)).hom ≫ (α_ _ _ _).inv = _
    simp only [whiskerLeft_comp_assoc]

variable [PivotalCategoryB C] (K : X → SignedCoupon obj)

/-- The morphism between the products of the objects at the ends of two rows that a morphism between
the objects of the rows gives. -/
def wordHom {a b : List (L × Bool)} (f : rowObj (endRow obj a) ⟶ rowObj (endRow obj b)) :
    listObj (signedEnd obj) a ⟶ listObj (signedEnd obj) b :=
  (wordIso obj a).hom ≫ f ≫ (wordIso obj b).inv

/-- The morphism that a drawing denotes, between the products of the objects at its ends. -/
def denoteWord {a b : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K b) :
    listObj (signedEnd obj) a ⟶ listObj (signedEnd obj) b :=
  wordHom ((denote K).map d)

variable {K}

omit [PivotalCategoryB C] in
/-- The identity of a row gives the identity of the product of its ends. -/
theorem wordHom_id (a : List (L × Bool)) :
    wordHom (𝟙 (rowObj (endRow obj a))) = 𝟙 (listObj (signedEnd obj) a) := by
  simp [wordHom]

omit [PivotalCategoryB C] in
/-- Composites give composites. -/
theorem wordHom_comp {a b c : List (L × Bool)} (f : rowObj (endRow obj a) ⟶ rowObj (endRow obj b))
    (g : rowObj (endRow obj b) ⟶ rowObj (endRow obj c)) :
    wordHom (f ≫ g) = wordHom f ≫ wordHom g := by
  simp [wordHom]

/-- Vertical strands denote the identity. -/
theorem denoteWord_id (a : List (L × Bool)) : denoteWord K (𝟙 (drawingRow K a)) = 𝟙 _ :=
  (congrArg wordHom ((denote K).map_id (drawingRow K a))).trans (wordHom_id a)

/-- Two drawings above each other. -/
theorem denoteWord_comp {a b c : List (L × Bool)} (d : drawingRow K a ⟶ drawingRow K b)
    (e : drawingRow K b ⟶ drawingRow K c) :
    denoteWord K (d ≫ e) = denoteWord K d ≫ denoteWord K e :=
  (congrArg wordHom ((denote K).map_comp d e)).trans (wordHom_comp _ _)

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem left_aux {S S' A B P W W' U V V' : C} (w : W ≅ S) (e : S ≅ P ⊗ A) (f : A ⟶ B)
    (e' : S' ≅ P ⊗ B) (w' : W' ≅ S') (p : U ≅ P) (u : V ≅ A) (v : V' ≅ B) (k : W ≅ U ⊗ V)
    (k' : W' ≅ U ⊗ V') (h : w.hom ≫ e.hom = k.hom ≫ (p.hom ⊗ₘ u.hom))
    (h' : w'.hom ≫ e'.hom = k'.hom ≫ (p.hom ⊗ₘ v.hom)) :
    w.hom ≫ (e.hom ≫ P ◁ f ≫ e'.inv) ≫ w'.inv = k.hom ≫ U ◁ (u.hom ≫ f ≫ v.inv) ≫ k'.inv := by
  have h₁ : e'.inv ≫ w'.inv = (p.inv ⊗ₘ v.inv) ≫ k'.inv := by
    rw [← cancel_epi (w'.hom ≫ e'.hom)]
    conv_rhs => rw [h']
    simp
  simp only [Category.assoc, h₁, reassoc_of% h, MonoidalCategory.tensorHom_def]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem right_aux {S S' A B Q W W' U V V' : C} (w : W ≅ S) (e : S ≅ A ⊗ Q) (f : A ⟶ B)
    (e' : S' ≅ B ⊗ Q) (w' : W' ≅ S') (p : U ≅ Q) (u : V ≅ A) (v : V' ≅ B) (k : W ≅ V ⊗ U)
    (k' : W' ≅ V' ⊗ U) (h : w.hom ≫ e.hom = k.hom ≫ (u.hom ⊗ₘ p.hom))
    (h' : w'.hom ≫ e'.hom = k'.hom ≫ (v.hom ⊗ₘ p.hom)) :
    w.hom ≫ (e.hom ≫ f ▷ Q ≫ e'.inv) ≫ w'.inv = k.hom ≫ (u.hom ≫ f ≫ v.inv) ▷ U ≫ k'.inv := by
  have h₁ : e'.inv ≫ w'.inv = (v.inv ⊗ₘ p.inv) ≫ k'.inv := by
    rw [← cancel_epi (w'.hom ≫ e'.hom)]
    conv_rhs => rw [h']
    simp
  simp only [Category.assoc, h₁, reassoc_of% h, tensorHom_def']
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  simp

/-- Vertical strands on the left of a drawing. -/
theorem denoteWord_leftStrands (p : List (L × Bool)) {a b : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K b) :
    denoteWord K (a := p ++ a) (b := p ++ b) ((leftStrands p).map d) =
      onRight p (denoteWord K d) := by
  refine (congrArg wordHom (denote_map_leftStrands p d)).trans ?_
  refine left_aux (wordIso obj (p ++ a)) _ _ _ (wordIso obj (p ++ b)) (wordIso obj p)
    (wordIso obj a) (wordIso obj b) (appIso _ p a) (appIso _ p b) ?_ ?_
  · exact wordIso_append p a
  · exact wordIso_append p b

/-- Vertical strands on the right of a drawing. -/
theorem denoteWord_rightStrands (q : List (L × Bool)) {a b : List (L × Bool)}
    (d : drawingRow K a ⟶ drawingRow K b) :
    denoteWord K (a := a ++ q) (b := b ++ q) ((rightStrands q).map d) =
      onLeft (denoteWord K d) q := by
  refine (congrArg wordHom (denote_map_rightStrands q d)).trans ?_
  refine right_aux (wordIso obj (a ++ q)) _ _ _ (wordIso obj (b ++ q)) (wordIso obj q)
    (wordIso obj a) (wordIso obj b) (appIso _ a q) (appIso _ b q) ?_ ?_
  · exact wordIso_append a q
  · exact wordIso_append b q

/-- The morphism of a piece alone, between the products of the objects at its ends. -/
def denotePiece (K : X → SignedCoupon obj) (x : DrawingPiece obj X) :
    listObj (signedEnd obj) (pieceDom K x) ⟶ listObj (signedEnd obj) (pieceCod K x) :=
  denoteWord K (drawingLayer K [] x [] _ _ (List.append_nil _) (List.append_nil _))

/-- The morphism of a layer. -/
theorem denoteWord_layer (p : List (L × Bool)) (x : DrawingPiece obj X) (q a b : List (L × Bool))
    (ha : p ++ (pieceDom K x ++ q) = a) (hb : p ++ (pieceCod K x ++ q) = b) :
    denoteWord K (drawingLayer K p x q a b ha hb) =
      inWord p q ha.symm hb.symm (denotePiece K x) := by
  subst ha hb
  have h : ∀ {p' : List (L × Bool)} (_ : p = p')
      (ha : p' ++ (pieceDom K x ++ q) = p ++ (pieceDom K x ++ q))
      (hb : p' ++ (pieceCod K x ++ q) = p ++ (pieceCod K x ++ q)),
      drawingLayer K p x q _ _ rfl rfl = drawingLayer K p' x q _ _ ha hb := by
    rintro _ rfl _ _
    rfl
  rw [h (List.append_nil p).symm (by simp) (by simp)]
  refine (denoteWord_leftStrands p (a := pieceDom K x ++ q) (b := pieceCod K x ++ q)
    ((rightStrands q).map (drawingLayer K [] x [] _ _ (List.append_nil _)
      (List.append_nil _)))).trans ((congrArg (onRight p) (denoteWord_rightStrands q _)).trans ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The morphism of a drawing**, layer by layer. -/
theorem layersValue_denotePiece {a b : Drawings K} (d : a ⟶ b) :
    layersValue (denotePiece K) d = denoteWord K d := by
  induction d with
  | nil => exact (denoteWord_id _).symm
  | cons d l ih =>
    obtain ⟨⟨p, x, q⟩, rfl, rfl⟩ := l
    exact (congrArg₂ (· ≫ ·) ih (denoteWord_layer p x q _ _ rfl rfl).symm).trans
      (denoteWord_comp _ _).symm

variable (K) in
/-- The lowest and the highest points of the strands as coevaluations and evaluations of the objects
at their ends. -/
def drawingPairing : LetterPairing (signedEnd obj) (oppositeEnd (L := L)) where
  flip_flip l := by simp [oppositeEnd]
  unit l := denoteWord K (cupLeft K l.1 l.2)
  counit l := denoteWord K (capRight K l.1 l.2)
  zig := by
    rintro ⟨x, b⟩
    refine Eq.trans (congrArg₂ (· ≫ ·) ?_ ?_)
      ((denoteWord_comp (K := K) (a := [(x, b)]) (b := [(x, b), (x, !b), (x, b)])
        (c := [(x, b)]) _ _).symm.trans ((congrArg wordHom (denote_map_zagzig (K := K) x b)).trans
          (wordHom_id [(x, b)])))
    · rw [← onRight_eq_inWord]
      exact (denoteWord_leftStrands [(x, b)] (cupLeft K x b)).symm
    · refine Eq.trans ?_ (denoteWord_rightStrands [(x, b)] (capRight K x b)).symm
      exact (Category.id_comp _).trans ((Category.comp_id _).trans (onRight_nil _))
  zag := by
    have h : ∀ (x : L) (b : Bool),
        onLeft (o := signedEnd obj) (denoteWord K (cupRight K x b)) [(x, b)] ≫
          onRight [(x, b)] (denoteWord K (capLeft K x b)) = 𝟙 (listObj (signedEnd obj) [(x, b)]) :=
      fun x b => (congrArg₂ (· ≫ ·) (denoteWord_rightStrands [(x, b)] (cupRight K x b)).symm
        (denoteWord_leftStrands [(x, b)] (capLeft K x b)).symm).trans
          ((denoteWord_comp (K := K) (a := [(x, b)]) (b := [(x, b), (x, !b), (x, b)])
            (c := [(x, b)]) _ _).symm.trans
              ((congrArg wordHom (denote_map_zigzag (K := K) x b)).trans (wordHom_id [(x, b)])))
    have h' : ∀ {A B : List (L × Bool)} (f : listObj (signedEnd obj) A ⟶ listObj (signedEnd obj) B)
        (W : List (L × Bool)), inWord [] W rfl rfl f = onLeft f W := fun f W =>
      (Category.id_comp _).trans ((Category.comp_id _).trans (onRight_nil _))
    rintro ⟨x, b⟩
    cases b
    · exact (congrArg₂ (· ≫ ·) (h' (denoteWord K (cupRight K x true)) [(x, true)])
        (onRight_eq_inWord [(x, true)] (denoteWord K (capLeft K x true))).symm).trans (h x true)
    · exact (congrArg₂ (· ≫ ·) (h' (denoteWord K (cupRight K x false)) [(x, false)])
        (onRight_eq_inWord [(x, false)] (denoteWord K (capLeft K x false))).symm).trans (h x false)

/-- The morphism of a vertex. -/
theorem denotePiece_vertex (a : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    denotePiece K (.inl ⟨a, φ⟩) = φ ≫ (wordIso obj a).inv :=
  (congrArg wordHom (denote_map_vertexLayer a φ)).trans (Category.id_comp _)

/-- The morphism of a lowest point whose left end runs up. -/
theorem denotePiece_cup_true (x : L) :
    denotePiece K (.inr (.inl (x, true, false))) =
      η_ (obj x) (obj x)ᘁ ≫ obj x ◁ (ρ_ (obj x)ᘁ).inv :=
  (congrArg wordHom (denote_map_cupRight_true (K := K) x)).trans (Category.id_comp _)

/-- The morphism of a lowest point whose left end runs down. -/
theorem denotePiece_cup_false (x : L) :
    denotePiece K (.inr (.inl (x, false, false))) =
      (η_ (obj x)ᘁ (obj x)ᘁᘁ ≫ (obj x)ᘁ ◁ (pivotalIso (obj x)).inv) ≫
        (obj x)ᘁ ◁ (ρ_ (obj x)).inv :=
  (congrArg wordHom (denote_map_turn_false (K := K) x).1).trans (Category.id_comp _)

/-- The morphism of a highest point whose left end runs up. -/
theorem denotePiece_cap_true (x : L) :
    denotePiece K (.inr (.inl (x, true, true))) =
      obj x ◁ (ρ_ (obj x)ᘁ).hom ≫ (pivotalIso (obj x)).hom ▷ (obj x)ᘁ ≫ ε_ (obj x)ᘁ (obj x)ᘁᘁ :=
  (congrArg wordHom (denote_map_capRight_true (K := K) x)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The morphism of a highest point whose left end runs down. -/
theorem denotePiece_cap_false (x : L) :
    denotePiece K (.inr (.inl (x, false, true))) =
      (obj x)ᘁ ◁ (ρ_ (obj x)).hom ≫ ε_ (obj x) (obj x)ᘁ :=
  (congrArg wordHom (denote_map_turn_false (K := K) x).2.2.2).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The morphism of a crossing with the arc coming from the left. -/
theorem denotePiece_crossRight (Y : Center C) (V : C) (b : Bool) :
    denotePiece (crossingCoupons C) (.inr (.inr (Y, (V, b), true))) =
      Y.1 ◁ (ρ_ (signedEnd id (V, b))).hom ≫ (Y.2.β (signedEnd id (V, b))).hom ≫
        signedEnd id (V, b) ◁ (ρ_ Y.1).inv :=
  congrArg wordHom (denote_map_crossRight Y V b)

/-- The morphism of a crossing with the arc coming from the right. -/
theorem denotePiece_crossLeft (Y : Center C) (V : C) (b : Bool) :
    denotePiece (crossingCoupons C) (.inr (.inr (Y, (V, b), false))) =
      signedEnd id (V, b) ◁ (ρ_ Y.1).hom ≫ (Y.2.β (signedEnd id (V, b))).inv ≫
        Y.1 ◁ (ρ_ (signedEnd id (V, b))).inv :=
  congrArg wordHom (denote_map_crossLeft Y V b)

end Drawing

end CategoryTheory.PivotalCategoryB
