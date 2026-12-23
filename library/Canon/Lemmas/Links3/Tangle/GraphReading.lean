/-
Sliced diagrams read as morphisms of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.Rebracketing
import Canon.Lemmas.Links3.Tangle.WordEquivalence
import Canon.Lemmas.RibbonDiagram.RowRibbon

/-!
# Sliced diagrams as expressions in elementary ribbon graphs

The strands of a sliced diagram are coloured by objects of a category `C` and its coupons by
morphisms of the category `RibbonDiagramB.Row C` of coloured ribbon graphs.  The simple tangles of
the diagram are then read one after the other as a morphism of this category.
-/

universe v u w w'

namespace Published3.GraphReading

open CategoryTheory MonoidalCategory RibbonDiagramB RibbonDiagramB.Row Diagram.Layered

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (F : I → C)

/-- The row of one end, when the strands of colour `i` are coloured by the object `F i`. -/
abbrev signed (a : TangleEnd I) : Row C :=
  FreeMonoidalCategory.of (F a.1, a.2)

/-- The row of signed colours of a row of ends, bracketed to the right. -/
def row : List (TangleEnd I) → Row C
  | [] => 𝟙_ (Row C)
  | a :: s => signed F a ⊗ row s

/-- The entries of the row of a row of ends. -/
theorem ends_row (s : List (TangleEnd I)) : ends (row F s) = s.map (Prod.map F _root_.id) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg ((F a.1, a.2) :: ·) ih

/-- The end `a` and the end with the other direction are dual to each other. -/
@[instance_reducible]
def pairing : (a : TangleEnd I) → ExactPairing (signed F a) (signed F a.flip)
  | (i, true) => dualRowPairing (pos (F i))
  | (i, false) => dualRowPairing (neg (F i))

attribute [local instance] pairing

variable {bot top : K → List (TangleEnd I)}

/-- The row below an elementary tangle. -/
def pieceBot (bot : K → List (TangleEnd I)) : ElementaryTangle I K → Row C
  | .inl k => row F (bot k)
  | .inr (.inl a) => signed F a.flip ⊗ signed F a
  | .inr (.inr (.inl _)) => 𝟙_ (Row C)
  | .inr (.inr (.inr (a, b, _))) => signed F a ⊗ signed F b

/-- The row above an elementary tangle. -/
def pieceTop (top : K → List (TangleEnd I)) : ElementaryTangle I K → Row C
  | .inl k => row F (top k)
  | .inr (.inl _) => 𝟙_ (Row C)
  | .inr (.inr (.inl a)) => signed F a ⊗ signed F a.flip
  | .inr (.inr (.inr (a, b, _))) => signed F b ⊗ signed F a

/-- The crossing of two rows, in which the first one passes over the second one or under it. -/
def crossHom (X Y : Row C) : Bool → (X ⊗ Y ⟶ Y ⊗ X)
  | true => (β_ X Y).hom
  | false => (β_ Y X).inv

/-- The morphism of an elementary tangle: the coupon `k` is read as `G k`, a cap and a cup are read
as the evaluation and the coevaluation of an end, and a crossing as the braiding or its inverse. -/
def pieceHom (G : ∀ k, row F (bot k) ⟶ row F (top k)) :
    (g : ElementaryTangle I K) → (pieceBot F bot g ⟶ pieceTop F top g)
  | .inl k => G k
  | .inr (.inl a) => ε_ (signed F a) (signed F a.flip)
  | .inr (.inr (.inl a)) => η_ (signed F a) (signed F a.flip)
  | .inr (.inr (.inr (a, b, over))) => crossHom (signed F a) (signed F b) over

theorem ends_pieceBot (g : ElementaryTangle I K) :
    ends (pieceBot F bot g) = (g.bottom bot).map (Prod.map F _root_.id) := by
  match g with
  | .inl k => exact ends_row F (bot k)
  | .inr (.inl _) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr (_, _, _))) => rfl

theorem ends_pieceTop (g : ElementaryTangle I K) :
    ends (pieceTop F top g) = (g.top top).map (Prod.map F _root_.id) := by
  match g with
  | .inl k => exact ends_row F (top k)
  | .inr (.inl _) => rfl
  | .inr (.inr (.inl _)) => rfl
  | .inr (.inr (.inr (_, _, _))) => rfl

/-- The ends of three rows side by side. -/
theorem ends_whisker (p q : List (TangleEnd I)) {X : Row C} {s : List (TangleEnd I)}
    (h : ends X = s.map (Prod.map F _root_.id)) :
    ends (row F p ⊗ X ⊗ row F q : Row C) = ends (row F (p ++ s ++ q)) := by
  simp [ends_tensor, ends_row, h]

/-- The morphism of a word of simple tangles that leads from the row `s` to the row `t`. -/
noncomputable def wordHom (G : ∀ k, row F (bot k) ⟶ row F (top k)) {t : List (TangleEnd I)} :
    (w : List (SimpleTangle I K)) → {s : List (TangleEnd I)} →
      IsPath TangleEnd.flip bot top s w t → (row F s ⟶ row F t)
  | [], _, h => rebracket (congrArg (fun r => ends (row F r)) h)
  | (p, g, q) :: w, _, h =>
    rebracket ((congrArg (fun r => ends (row F r)) h.1).trans
        (ends_whisker F p q (ends_pieceBot F g)).symm) ≫
      row F p ◁ pieceHom F G g ▷ row F q ≫
        rebracket (ends_whisker F p q (ends_pieceTop F g)) ≫ wordHom G w h.2

variable {F} (G : ∀ k, row F (bot k) ⟶ row F (top k)) {s t r : List (TangleEnd I)}
  {w w' : List (SimpleTangle I K)} {X Y Z : Row C}

/-- The word `w` of simple tangles from the row `s` to the row `t` is read as the morphism `f`, up
to the brackets of the rows. -/
def Reads (s : List (TangleEnd I)) (w : List (SimpleTangle I K)) (t : List (TangleEnd I))
    (f : X ⟶ Y) : Prop :=
  ∃ h : IsPath TangleEnd.flip bot top s w t, Agree f (wordHom F G w h)

theorem isPath_nil (s : List (TangleEnd I)) : IsPath TangleEnd.flip bot top s [] s :=
  rfl

instance (h : IsPath TangleEnd.flip bot top s [] t) : IsRebracketing (wordHom F G [] h) :=
  inferInstanceAs (IsRebracketing (rebracket _))

namespace Reads

variable {G}

theorem wordHom (h : IsPath TangleEnd.flip bot top s w t) :
    Reads G s w t (GraphReading.wordHom F G w h) :=
  ⟨h, .refl _⟩

/-- Two readings of a word between the same rows are equal. -/
theorem eq {f f' : X ⟶ Y} (h : Reads G s w t f) (h' : Reads G s w t f') : f = f' := by
  obtain ⟨h, hf⟩ := h
  obtain ⟨h', hf'⟩ := h'
  exact (hf.trans hf'.symm).eq

theorem agree {X' Y' : Row C} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : Reads G s w t f)
    (h' : Agree f' f) : Reads G s w t f' := by
  obtain ⟨h, hf⟩ := h
  exact ⟨h, h'.trans hf⟩

/-- The entries of the source of a reading. -/
theorem ends_eq {f : X ⟶ Y} (h : Reads G s w t f) : ends X = s.map (Prod.map F _root_.id) := by
  obtain ⟨-, a, b, ha, -⟩ := h
  exact ha.ends_eq.trans (ends_row F s)

/-- The entries of the target of a reading. -/
theorem ends_eq' {f : X ⟶ Y} (h : Reads G s w t f) : ends Y = t.map (Prod.map F _root_.id) := by
  obtain ⟨-, a, b, -, hb, -⟩ := h
  exact hb.ends_eq.trans (ends_row F t)

/-- Vertical strands are read as a rebracketing. -/
theorem nil (f : X ⟶ Y) [IsRebracketing f] (hX : ends X = s.map (Prod.map F _root_.id)) :
    Reads G s [] s f :=
  ⟨isPath_nil s, .of_isRebracketing _ _ (hX.trans (ends_row F s).symm)⟩

/-- A stack of two words is read as the composite. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (h : Reads G s w t f) (h' : Reads G t w' r g) :
    Reads G s (w ++ w') r (f ≫ g) := by
  obtain ⟨h, hf⟩ := h
  obtain ⟨h', hg⟩ := h'
  refine ⟨SlicedTangle.isPath_append h h', ?_⟩
  refine (hf.comp hg).trans ?_
  clear hf hg f g
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact .of_comp_left (GraphReading.wordHom F G [] (isPath_nil s)) _
  | cons l w ih =>
    obtain ⟨p, g, q⟩ := l
    refine Agree.trans ?_ ((Agree.refl _).comp ((Agree.refl _).comp ((Agree.refl _).comp (ih h.2))))
    simp only [GraphReading.wordHom, Category.assoc]
    exact .refl _

/-- A reading, when the word and its rows of ends are written in another way. -/
theorem copy {s' t' : List (TangleEnd I)} {f : X ⟶ Y} (h : Reads G s w t f) (hs : s = s')
    (hw : w = w') (ht : t = t') : Reads G s' w' t' f := by
  subst hs hw ht
  exact h

/-- Rebracketings below a word are not seen. -/
theorem of_comp_left {f : Y ⟶ Z} (a : X ⟶ Y) [IsRebracketing a] (h : Reads G s w t f) :
    Reads G s w t (a ≫ f) :=
  h.agree (.of_comp_left a f)

/-- Rebracketings above a word are not seen. -/
theorem of_comp_right {f : X ⟶ Y} (h : Reads G s w t f) (b : Y ⟶ Z) [IsRebracketing b] :
    Reads G s w t (f ≫ b) :=
  h.agree (.of_comp_right f b)

/-- The morphism of a word does not depend on the way in which the two rows are written. -/
theorem agree_wordHom {s' t' : List (TangleEnd I)} (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top s' w t') (hs : s = s') (ht : t = t') :
    Agree (GraphReading.wordHom F G w h) (GraphReading.wordHom F G w h') := by
  subst hs ht
  exact .refl _

/-- The entries of the row of two rows side by side. -/
theorem ends_row_append (s t : List (TangleEnd I)) :
    ends (row F s ⊗ row F t : Row C) = ends (row F (s ++ t)) := by
  simp [ends_tensor, ends_row]

/-- A word beside vertical strands is read as the morphism of the word beside their rows. -/
theorem whisker {f : X ⟶ Y} (h : Reads G s w t f) (p q : List (TangleEnd I)) {P Q : Row C}
    (hP : ends P = ends (row F p)) (hQ : ends Q = ends (row F q)) :
    Reads G (p ++ s ++ q) (w.map (Layer.whisker p q)) (p ++ t ++ q) (P ◁ f ▷ Q) := by
  obtain ⟨h, hf⟩ := h
  refine ⟨SlicedTangle.isPath_whisker p q h, ((hf.whiskerRight hQ).whiskerLeft hP).trans ?_⟩
  clear hf hP hQ f
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    exact .of_isRebracketing (row F p ◁ GraphReading.wordHom F G [] (isPath_nil s) ▷ row F q)
      (GraphReading.wordHom F G [] (isPath_nil (p ++ s ++ q))) (ends_whisker F p q (ends_row F s))
  | cons l w ih =>
    obtain ⟨p', g, q'⟩ := l
    simp only [GraphReading.wordHom, comp_whiskerRight, whiskerLeft_comp]
    refine Agree.comp (.of_isRebracketing _ _ (ends_whisker F p q (ends_row F s)))
      (Agree.comp ?_ (Agree.comp (.of_isRebracketing _ _ ?_)
        ((ih h.2).trans (agree_wordHom _ _ ?_ rfl))))
    · exact (((Agree.whiskerLeft_whiskerRight _ _ _).trans ((Agree.whiskerRight_whiskerRight _ _ _
        ).whiskerLeft rfl)).whiskerLeft rfl).trans ((Agree.whiskerLeft_whiskerLeft _ _ _).trans
          (((Agree.refl _).whiskerRight (ends_row_append q' q)).whiskerLeft (ends_row_append p p')))
    · simp [ends_row, ends_tensor]
    · simp [Layer.cod, ElementaryTangle.top]

/-- A word beside vertical strands on its left. -/
theorem whiskerLeft {f : X ⟶ Y} (h : Reads G s w t f) (p : List (TangleEnd I)) {P : Row C}
    (hP : ends P = ends (row F p)) :
    Reads G (p ++ s) (w.map (Layer.whisker p [])) (p ++ t) (P ◁ f) := by
  have h := (h.whisker p [] hP (Q := 𝟙_ (Row C)) rfl).agree
    ((Agree.whiskerRight_unit f).symm.whiskerLeft rfl)
  rwa [List.append_nil, List.append_nil] at h

/-- A word beside vertical strands on its right. -/
theorem whiskerRight {f : X ⟶ Y} (h : Reads G s w t f) (q : List (TangleEnd I)) {Q : Row C}
    (hQ : ends Q = ends (row F q)) :
    Reads G (s ++ q) (w.map (Layer.whisker [] q)) (t ++ q) (f ▷ Q) :=
  (h.whisker [] q (P := 𝟙_ (Row C)) rfl hQ).agree (Agree.unit_whiskerLeft (f ▷ Q)).symm

/-- An elementary tangle is read as its morphism. -/
theorem piece (g : ElementaryTangle I K) :
    Reads G (g.bottom bot) [([], g, [])] (g.top top) (pieceHom F G g) := by
  exact ⟨(SlicedTangle.ofElementary g).2, Agree.symm ((Agree.of_comp_left _ _).trans
    ((Agree.of_comp_right _ _
      (hb := inferInstanceAs (IsRebracketing (rebracket _ ≫ rebracket _)))).trans
      ((Agree.unit_whiskerLeft _).trans (.whiskerRight_unit _))))⟩

/-- A coupon is read as its morphism. -/
theorem node (k : K) : Reads G (bot k) [([], Piece.node k, [])] (top k) (G k) :=
  piece (Piece.node k)

/-- A cap is read as the evaluation. -/
theorem cap (a : TangleEnd I) :
    Reads G [a.flip, a] [([], Piece.cap a, [])] [] (ε_ (signed F a) (signed F a.flip)) :=
  piece (Piece.cap a)

/-- A cup is read as the coevaluation. -/
theorem cup (a : TangleEnd I) :
    Reads G [] [([], Piece.cup a, [])] [a, a.flip] (η_ (signed F a) (signed F a.flip)) :=
  piece (Piece.cup a)

/-- A crossing is read as the braiding or its inverse. -/
theorem cross (a b : TangleEnd I) (over : Bool) :
    Reads G [a, b] [([], Piece.cross a b over, [])] [b, a]
      (crossHom (signed F a) (signed F b) over) :=
  piece (Piece.cross a b over)

end Reads

variable {G}

/-- If two words have a common reading, then they can be replaced by each other, beside vertical
strands, inside a longer word. -/
theorem Reads.replace {x y : List (TangleEnd I)} {M M' A B : List (SimpleTangle I K)} {f : X ⟶ Y}
    (hf : Reads G x M y f) (hf' : Reads G x M' y f) (p q : List (TangleEnd I))
    (hA : IsPath TangleEnd.flip bot top s A (p ++ x ++ q))
    (hB : IsPath TangleEnd.flip bot top (p ++ y ++ q) B t)
    (h : IsPath TangleEnd.flip bot top s (A ++ M.map (Layer.whisker p q) ++ B) t)
    (h' : IsPath TangleEnd.flip bot top s (A ++ M'.map (Layer.whisker p q) ++ B) t) :
    GraphReading.wordHom F G _ h = GraphReading.wordHom F G _ h' := by
  have key : ∀ {N : List (SimpleTangle I K)}, Reads G x N y f → Reads G s
      (A ++ N.map (Layer.whisker p q) ++ B) t ((GraphReading.wordHom F G A hA ≫ rebracket
        (ends_whisker F p q (hf.ends_eq)).symm ≫ row F p ◁ f ▷ row F q) ≫ rebracket
          (ends_whisker F p q hf.ends_eq') ≫ GraphReading.wordHom F G B hB) := fun hN =>
    ((wordHom hA).comp ((hN.whisker p q rfl rfl).of_comp_left _)).comp ((wordHom hB).of_comp_left _)
  exact ((wordHom h).eq (key hf)).trans ((key hf').eq (wordHom h'))

/-- Two words have a common reading. -/
def HaveCommonReading (G : ∀ k, row F (bot k) ⟶ row F (top k)) (M M' : List (SimpleTangle I K)) :
    Prop :=
  ∃ (x y : List (TangleEnd I)) (X Y : Row C) (f : X ⟶ Y), Reads G x M y f ∧ Reads G x M' y f

/-- Two words with equal readings have a common reading. -/
theorem HaveCommonReading.of_eq {x y : List (TangleEnd I)} {M M' : List (SimpleTangle I K)}
    {f f' : X ⟶ Y} (hf : Reads G x M y f) (hf' : Reads G x M' y f') (h : f = f') :
    HaveCommonReading G M M' :=
  ⟨x, y, X, Y, f, hf, h ▸ hf'⟩

/-- If the two sides of every replacement of `R` have a common reading, then diagrams that differ by
a replacement are read as the same morphism. -/
theorem wordHom_eq_of_localStep {R : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop}
    (hR : ∀ M M', R M M' → M ≠ [] ∧ HaveCommonReading G M M')
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top s w' t)
    (hw : LocalStep R w w') : wordHom F G w h = wordHom F G w' h' := by
  obtain ⟨A, B, M, M', p, q, hM, rfl, rfl⟩ := hw
  obtain ⟨hne, x, y, X, Y, f, hf, hf'⟩ := hR M M' hM
  obtain ⟨b, h₁, hB⟩ := SlicedWord.isPath_append_iff.1 h
  obtain ⟨a, hA, h₂⟩ := SlicedWord.isPath_append_iff.1 h₁
  have ha : a = p ++ x ++ q := by
    cases M with
    | nil => exact absurd rfl hne
    | cons l M => simp [h₂.1, hf.choose.1, Layer.dom, Layer.whisker]
  subst ha
  obtain rfl := SlicedWord.isPath_unique h₂ (SlicedTangle.isPath_whisker p q hf.choose)
  exact hf.replace hf' p q hA hB h h'

/-- If the two sides of every replacement of `R` have a common reading, then equivalent diagrams are
read as the same morphism. -/
theorem wordHom_eq_of_locallyEquivalent
    {R : List (SimpleTangle I K) → List (SimpleTangle I K) → Prop}
    (hR : ∀ M M', R M M' → M ≠ [] ∧ HaveCommonReading G M M') {T T' : SlicedTangle bot top s t}
    (h : SlicedTangle.LocallyEquivalent R T T') : wordHom F G T.1 T.2 = wordHom F G T'.1 T'.2 := by
  induction h with
  | rel T T' h => exact wordHom_eq_of_localStep hR T.2 T'.2 h
  | refl T => rfl
  | symm T T' _ ih => exact ih.symm
  | trans T T' T'' _ _ ih ih' => exact ih.trans ih'

end Published3.GraphReading
