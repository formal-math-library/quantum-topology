/-
The value of a closed diagram is the trace of the value of the diagram.
-/
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Published3.Tangle.Closure
import Canon.Published3.Tangle.Evaluation

/-!
# Values of closures

A diagram whose strands run upwards at its ends is closed around its right side.  In a ribbon
category the value of the closed diagram is the trace of the value of the diagram.

## Main results

* `Published3.ClosureValue.evaluation_partialRightClosure`: closing the last strand is the right
  partial trace.
* `Published3.ClosureValue.evaluation_rightClosure`: closing all strands is the trace.
-/

universe u v w w'

namespace Published3.ClosureValue

open CategoryTheory MonoidalCategory Diagram.Layered SlicedTangle

variable {I : Type w} {K : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (F : I → C)

/-- The identity between the objects of two equal rows. -/
def cast {s t : List (TangleEnd I)} (h : s = t) : endsObject F s ⟶ endsObject F t :=
  eqToHom (congrArg (endsObject F) h)

theorem cast_self {s : List (TangleEnd I)} (h : s = s) : cast F h = 𝟙 _ := rfl

theorem cast_cons (a : TangleEnd I) {s t : List (TangleEnd I)} (h : s = t) :
    cast F (congrArg (a :: ·) h) = a.toObject F ◁ cast F h := by
  subst h
  exact (whiskerLeft_id _ _).symm

@[reassoc]
theorem cast_comp_cast {s t r : List (TangleEnd I)} (h : s = t) (h' : t = r) :
    cast F h ≫ cast F h' = cast F (h.trans h') :=
  eqToHom_trans _ _

/-- Strands on the left of a morphism between rows are added one after the other. -/
theorem endsWhisker_cons (a : TangleEnd I) (p q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    (f : endsObject F s ⟶ endsObject F t) :
    endsWhisker F (a :: p) q f = a.toObject F ◁ endsWhisker F p q f := by
  dsimp only [endsWhisker, List.cons_append, endsObjectAppend, endsObject]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

/-- Without strands on the left. -/
theorem endsWhisker_nil_left (q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    (f : endsObject F s ⟶ endsObject F t) :
    endsWhisker F [] q f =
      (endsObjectAppend F s q).hom ≫ f ▷ endsObject F q ≫ (endsObjectAppend F t q).inv := by
  dsimp only [endsWhisker, List.nil_append, endsObjectAppend, endsObject]
  simp only [Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- The rebracketing of three rows. -/
theorem append_append (s r q : List (TangleEnd I)) :
    (endsObjectAppend F (s ++ r) q).hom ≫ (endsObjectAppend F s r).hom ▷ endsObject F q =
      cast F (List.append_assoc s r q) ≫ (endsObjectAppend F s (r ++ q)).hom ≫
        endsObject F s ◁ (endsObjectAppend F r q).hom ≫
          (α_ (endsObject F s) (endsObject F r) (endsObject F q)).inv := by
  induction s with
  | nil =>
    refine Eq.trans ?_ (Category.id_comp _).symm
    dsimp only [List.nil_append, endsObjectAppend, endsObject]
    simp only [Iso.symm_hom]
    monoidal
  | cons a s ih =>
    refine Eq.trans ?_ (congrArg (· ≫ _) (cast_cons F a (List.append_assoc s r q))).symm
    have h := congrArg (fun f => a.toObject F ◁ f ≫
      (α_ (a.toObject F) (endsObject F s ⊗ endsObject F r) (endsObject F q)).inv ≫
        (α_ (a.toObject F) (endsObject F s) (endsObject F r)).inv ▷ endsObject F q) ih
    dsimp only [List.cons_append, endsObjectAppend, endsObject] at h ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    exact Eq.trans (by monoidal) (h.trans (by monoidal))

/-- Further strands on the right of a morphism between rows. -/
theorem endsWhisker_append (p r q : List (TangleEnd I)) {s t : List (TangleEnd I)}
    (f : endsObject F s ⟶ endsObject F t) :
    endsWhisker F p (r ++ q) f = cast F (List.append_assoc (p ++ s) r q).symm ≫
      ((endsObjectAppend F (p ++ s ++ r) q).hom ≫ endsWhisker F p r f ▷ endsObject F q ≫
        (endsObjectAppend F (p ++ t ++ r) q).inv) ≫ cast F (List.append_assoc (p ++ t) r q) := by
  induction p with
  | nil =>
    rw [endsWhisker_nil_left, endsWhisker_nil_left]
    have hi : ∀ s : List (TangleEnd I), (endsObjectAppend F s r).inv ▷ endsObject F q ≫
        (endsObjectAppend F (s ++ r) q).inv = (α_ _ _ _).hom ≫
          endsObject F s ◁ (endsObjectAppend F r q).inv ≫ (endsObjectAppend F s (r ++ q)).inv ≫
            cast F (List.append_assoc s r q).symm := fun s => by
      have h : endsObjectAppend F (s ++ r) q ≪≫ whiskerRightIso (endsObjectAppend F s r) _ =
          eqToIso (congrArg (endsObject F) (List.append_assoc s r q)) ≪≫
            endsObjectAppend F s (r ++ q) ≪≫ whiskerLeftIso _ (endsObjectAppend F r q) ≪≫
              (α_ _ _ _).symm := Iso.ext (append_append F s r q)
      simpa [cast] using congrArg Iso.inv h
    have h := append_append F s r q
    simp only [List.nil_append, comp_whiskerRight, Category.assoc, reassoc_of% h, hi,
      cast_comp_cast, cast_comp_cast_assoc, cast_self, Category.comp_id, Category.id_comp]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
    simp
  | cons a p ih =>
    rw [endsWhisker_cons, endsWhisker_cons, ih]
    have h := cast_cons F a (List.append_assoc (p ++ s) r q).symm
    have h' := cast_cons F a (List.append_assoc (p ++ t) r q)
    refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ _ ≫ y) h h').symm
    dsimp only [List.cons_append, endsObjectAppend, endsObject]
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    monoidal

/-- The cup next to a row. -/
theorem endsWhisker_cup (i : I) (n : 𝟙_ C ⟶ F i ⊗ (F i)ᘁ) (s : List (TangleEnd I))
    (h : s = s ++ [] ++ [])
    (h' : s ++ [(i, true), (i, false)] ++ [] = s ++ [(i, true)] ++ [(i, false)]) :
    cast F h ≫ endsWhisker F s [] (s := []) (t := [(i, true), (i, false)])
        (n ≫ (endsObjectPair F (i, true) (i, false)).inv) ≫ cast F h' ≫
      (endsObjectAppend F (s ++ [(i, true)]) [(i, false)]).hom =
    (ρ_ _).inv ≫ endsObject F s ◁ n ≫ (α_ _ _ _).inv ≫
      ((endsObjectAppend F s [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).inv ⊗ₘ
        (ρ_ (F i)ᘁ).inv) := by
  induction s with
  | nil =>
    refine (Category.id_comp _).trans ?_
    refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
    dsimp [endsWhisker, endsObjectAppend, endsObjectPair, endsObject, TangleEnd.toObject,
      RibbonDiagramB.signedObj]
    simp only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  | cons a s ih =>
    have h₀ : s = s ++ [] ++ [] := List.tail_eq_of_cons_eq h
    have h₁ : s ++ [(i, true), (i, false)] ++ [] = s ++ [(i, true)] ++ [(i, false)] :=
      List.tail_eq_of_cons_eq h'
    have e := congrArg (fun f => a.toObject F ◁ f ≫ (α_ _ _ _).inv) (ih h₀ h₁)
    have e₀ : cast F h = a.toObject F ◁ cast F h₀ := cast_cons F a h₀
    have e₁ : cast F h' = a.toObject F ◁ cast F h₁ := cast_cons F a h₁
    rw [endsWhisker_cons, e₀]
    have key : ∀ {X A B D E P Q : C} (c : A ⟶ B) (w : B ⟶ D) (c' : D ⟶ E) (p : E ≅ P ⊗ Q),
        X ◁ c ≫ X ◁ w ≫ X ◁ c' ≫ (whiskerLeftIso X p ≪≫ (α_ X P Q).symm).hom =
          X ◁ (c ≫ w ≫ c' ≫ p.hom) ≫ (α_ X P Q).inv := by
      intros
      simp
    have key' : ∀ {X S T V V' : C} (n : 𝟙_ C ⟶ V ⊗ V') (p : T ≅ S ⊗ (V ⊗ 𝟙_ C)),
        X ◁ ((ρ_ S).inv ≫ S ◁ n ≫ (α_ S V V').inv ≫
          ((p ≪≫ whiskerLeftIso S (ρ_ V)).inv ⊗ₘ (ρ_ V').inv)) ≫ (α_ X T (V' ⊗ 𝟙_ C)).inv =
        (ρ_ (X ⊗ S)).inv ≫ (X ⊗ S) ◁ n ≫ (α_ (X ⊗ S) V V').inv ≫
          (((whiskerLeftIso X p ≪≫ (α_ X S (V ⊗ 𝟙_ C)).symm) ≪≫
            whiskerLeftIso (X ⊗ S) (ρ_ V)).inv ⊗ₘ (ρ_ V').inv) := by
      intros
      simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
      monoidal
    refine (congrArg (fun f => _ ≫ _ ≫ f ≫ _) e₁).trans ((key _ _ _ _).trans (e.trans ?_))
    exact key' _ _

/-- The cap next to a row. -/
theorem endsWhisker_cap (i : I) (c : F i ⊗ (F i)ᘁ ⟶ 𝟙_ C) (s : List (TangleEnd I))
    (h' : s ++ [(i, true)] ++ [(i, false)] = s ++ [(i, true), (i, false)] ++ [])
    (h : s ++ [] ++ [] = s) :
    (endsObjectAppend F (s ++ [(i, true)]) [(i, false)]).inv ≫ cast F h' ≫
      endsWhisker F s [] (s := [(i, true), (i, false)]) (t := [])
        ((endsObjectPair F (i, true) (i, false)).hom ≫ c) ≫ cast F h =
    ((endsObjectAppend F s [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).hom ⊗ₘ (ρ_ (F i)ᘁ).hom) ≫
      (α_ _ _ _).hom ≫ endsObject F s ◁ c ≫ (ρ_ _).hom := by
  induction s with
  | nil =>
    refine (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    dsimp [endsWhisker, endsObjectAppend, endsObjectPair, endsObject, TangleEnd.toObject,
      RibbonDiagramB.signedObj]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  | cons a s ih =>
    have h₀ : s ++ [] ++ [] = s := List.tail_eq_of_cons_eq h
    have h₁ : s ++ [(i, true)] ++ [(i, false)] = s ++ [(i, true), (i, false)] ++ [] :=
      List.tail_eq_of_cons_eq h'
    have e := congrArg (fun f => (α_ _ _ _).hom ≫ a.toObject F ◁ f) (ih h₁ h₀)
    have e₀ : cast F h = a.toObject F ◁ cast F h₀ := cast_cons F a h₀
    have e₁ : cast F h' = a.toObject F ◁ cast F h₁ := cast_cons F a h₁
    rw [endsWhisker_cons, e₀]
    have key : ∀ {X A B D E P Q : C} (c : B ⟶ A) (w : D ⟶ B) (c' : E ⟶ D) (p : E ≅ P ⊗ Q),
        (whiskerLeftIso X p ≪≫ (α_ X P Q).symm).inv ≫ X ◁ c' ≫ X ◁ w ≫ X ◁ c =
          (α_ X P Q).hom ≫ X ◁ (p.inv ≫ c' ≫ w ≫ c) := by
      intros
      simp
    have key' : ∀ {X S T V V' : C} (n : V ⊗ V' ⟶ 𝟙_ C) (p : T ≅ S ⊗ (V ⊗ 𝟙_ C)),
        (α_ X T (V' ⊗ 𝟙_ C)).hom ≫ X ◁ (((p ≪≫ whiskerLeftIso S (ρ_ V)).hom ⊗ₘ (ρ_ V').hom) ≫
          (α_ S V V').hom ≫ S ◁ n ≫ (ρ_ S).hom) =
        (((whiskerLeftIso X p ≪≫ (α_ X S (V ⊗ 𝟙_ C)).symm) ≪≫
            whiskerLeftIso (X ⊗ S) (ρ_ V)).hom ⊗ₘ (ρ_ V').hom) ≫
          (α_ (X ⊗ S) V V').hom ≫ (X ⊗ S) ◁ n ≫ (ρ_ (X ⊗ S)).hom := by
      intros
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      monoidal
    refine (congrArg (fun f => _ ≫ f ≫ _) e₁).trans ((key _ _ _ _).trans (e.trans ?_))
    exact key' _ _

variable [BraidedCategory C] {bot top : K → List (TangleEnd I)} (θ : 𝟭 C ≅ 𝟭 C)
  (G : ∀ k, endsObject F (bot k) ⟶ endsObject F (top k)) {s t r : List (TangleEnd I)}

/-- The value of a word of simple tangles between rows that are written in other ways. -/
theorem wordEvaluation_cast {w : List (SimpleTangle I K)} {s' t' : List (TangleEnd I)} (hs : s = s')
    (ht : t = t') (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top s' w t') :
    wordEvaluation θ F G w h' =
      cast F hs.symm ≫ wordEvaluation θ F G w h ≫ cast F ht := by
  subst hs ht
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value of a word with further strands on the right. -/
theorem wordEvaluation_whisker (q : List (TangleEnd I)) {w : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w t)
    (h' : IsPath TangleEnd.flip bot top (s ++ q) (w.map (Layer.whisker [] q)) (t ++ q)) :
    wordEvaluation θ F G (w.map (Layer.whisker [] q)) h' = (endsObjectAppend F s q).hom ≫
      wordEvaluation θ F G w h ▷ endsObject F q ≫ (endsObjectAppend F t q).inv := by
  induction w generalizing s with
  | nil =>
    obtain rfl : s = t := h
    refine (Iso.hom_inv_id _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  | cons l w ih =>
    obtain ⟨p, g, r⟩ := l
    obtain ⟨rfl, h⟩ := h
    have hd : p ++ ElementaryTangle.bottom bot g ++ r ++ q =
      p ++ ElementaryTangle.bottom bot g ++ (r ++ q) := h'.1
    have hw : IsPath TangleEnd.flip bot top (p ++ ElementaryTangle.top top g ++ (r ++ q))
      (w.map (Layer.whisker [] q)) (t ++ q) := h'.2
    have hr := List.append_assoc (p ++ ElementaryTangle.top top g) r q
    have e := (wordEvaluation_cast F θ G hr rfl (hr ▸ hw) hw).trans
      (congrArg (fun x => cast F hr.symm ≫ x ≫ 𝟙 _) (ih h (hr ▸ hw)))
    have e' : wordEvaluation θ F G (((p, g, r) :: w).map (Layer.whisker [] q)) h' =
        cast F hd ≫ endsWhisker F p (r ++ q) (ElementaryTangle.evaluation θ F G g) ≫
          wordEvaluation θ F G (w.map (Layer.whisker [] q)) hw := rfl
    have e'' : wordEvaluation θ F G ((p, g, r) :: w) ⟨rfl, h⟩ =
        endsWhisker F p r (ElementaryTangle.evaluation θ F G g) ≫ wordEvaluation θ F G w h :=
      Category.id_comp _
    refine (e'.trans ?_).trans (congrArg (fun x => _ ≫ x ▷ _ ≫ _) e'').symm
    rw [e, endsWhisker_append]
    simp only [Category.assoc, cast_comp_cast_assoc, cast_self, Category.id_comp]
    have key : ∀ {X X' Y Y' Z Z' Q : C} (a : X' ≅ X ⊗ Q) (b : Y' ≅ Y ⊗ Q) (c : Z' ≅ Z ⊗ Q)
        (f : X ⟶ Y) (g : Y ⟶ Z), a.hom ≫ f ▷ Q ≫ b.inv ≫ (b.hom ≫ g ▷ Q ≫ c.inv) ≫ 𝟙 Z' =
          a.hom ≫ (f ≫ g) ▷ Q ≫ c.inv := by
      intros
      simp
    exact key _ _ _ _ _

/-- The value of a word followed by another one is the composite of their values. -/
theorem wordEvaluation_append {w w' : List (SimpleTangle I K)}
    (h : IsPath TangleEnd.flip bot top s w t) (h' : IsPath TangleEnd.flip bot top t w' r)
    (h'' : IsPath TangleEnd.flip bot top s (w ++ w') r) :
    wordEvaluation θ F G (w ++ w') h'' =
      wordEvaluation θ F G w h ≫ wordEvaluation θ F G w' h' := by
  induction w generalizing s with
  | nil => cases h; exact (Category.id_comp _).symm
  | cons l w ih =>
    refine (congrArg (fun f => eqToHom (congrArg (endsObject F) h.1) ≫
      endsWhisker F l.1 l.2.2 (ElementaryTangle.evaluation θ F G l.2.1) ≫ f)
        (ih h.2 h''.2)).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- **Closing the last strand of a diagram around the right side is the right partial trace.** -/
theorem evaluation_partialRightClosure (i : I)
    (T : SlicedTangle bot top (s ++ [(i, true)]) (t ++ [(i, true)])) :
    (partialRightClosure [(i, true)] T).evaluation θ F G =
      ModifiedTrace.rightPartialTrace θ (F i)
        ((endsObjectAppend F s [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).inv ≫
          T.evaluation θ F G ≫
            (endsObjectAppend F t [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).hom) := by
  have hw : (partialRightClosure [(i, true)] T).1 =
      (s, .cup (i, true), []) :: (T.1.map (Layer.whisker [] [(i, false)]) ++
        [(t, .cap (i, false), [])]) := by
    simp [partialRightClosure, comp, copy, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
      nestedCups, nestedCaps, cupsWord, capsWord, dualEnds, Layer.whisker, TangleEnd.flip]
  have key : ∀ (T' : SlicedTangle bot top s t), T'.1 =
      (s, .cup (i, true), []) :: (T.1.map (Layer.whisker [] [(i, false)]) ++
        [(t, .cap (i, false), [])]) → T'.evaluation θ F G =
      ModifiedTrace.rightPartialTrace θ (F i)
        ((endsObjectAppend F s [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).inv ≫
          T.evaluation θ F G ≫
            (endsObjectAppend F t [(i, true)] ≪≫ whiskerLeftIso _ (ρ_ (F i))).hom) := by
    rintro ⟨_, h⟩ rfl
    have h₀ : s = s ++ [] ++ [] := h.1
    have h₁ : s ++ [(i, true), (i, false)] ++ [] = s ++ [(i, true)] ++ [(i, false)] := by simp
    have h₂ : t ++ [(i, true)] ++ [(i, false)] = t ++ [(i, true), (i, false)] ++ [] := by simp
    have h₃ : t ++ [] ++ [] = t := by simp
    have hT : IsPath TangleEnd.flip bot top (s ++ [(i, true)] ++ [(i, false)])
        (T.1.map (Layer.whisker [] [(i, false)])) (t ++ [(i, true)] ++ [(i, false)]) := by
      simpa using isPath_whisker [] [(i, false)] T.2
    have hT' : IsPath TangleEnd.flip bot top (s ++ [(i, true), (i, false)] ++ [])
        (T.1.map (Layer.whisker [] [(i, false)])) (t ++ [(i, true)] ++ [(i, false)]) :=
      h₁ ▸ hT
    have e₁ := wordEvaluation_append F θ G hT' (w' := [(t, .cap (i, false), [])]) ⟨h₂, h₃⟩ h.2
    have e₂ := wordEvaluation_cast F θ G h₁.symm rfl hT hT'
    have e₃ := wordEvaluation_whisker F θ G [(i, false)] T.2 hT
    have e₄ := endsWhisker_cup F i (η_ (F i) (F i)ᘁ) s h₀ h₁
    have e₅ := endsWhisker_cap F i (ModifiedTrace.twistedEvaluation θ (F i)) t h₂ h₃
    have comb : ∀ {X₀ X₁ X₂ X₃ X₄ Y₀ Y₁ Y₂ Y₃ Y₄ : C} {c₀ : X₀ ⟶ X₁} {w₀ : X₁ ⟶ X₂} {c₁ : X₂ ⟶ X₃}
        {a : X₃ ⟶ X₄} {f : X₄ ⟶ Y₄} {b : Y₄ ⟶ Y₃} {c₂ : Y₃ ⟶ Y₂} {w₁ : Y₂ ⟶ Y₁} {c₃ : Y₁ ⟶ Y₀}
        {x : X₀ ⟶ X₄} {y : Y₄ ⟶ Y₀} {g : X₂ ⟶ Y₃} {g' : X₃ ⟶ Y₃}, g = c₁ ≫ g' ≫ 𝟙 Y₃ →
        g' = a ≫ f ≫ b → c₀ ≫ w₀ ≫ c₁ ≫ a = x → b ≫ c₂ ≫ w₁ ≫ c₃ = y →
          c₀ ≫ w₀ ≫ g ≫ c₂ ≫ w₁ ≫ c₃ = x ≫ f ≫ y := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
      simp
    refine (congrArg (fun x => cast F h₀ ≫ endsWhisker F s [] (s := [])
      (t := [(i, true), (i, false)]) (η_ (F i) (F i)ᘁ ≫
        (endsObjectPair F (i, true) (i, false)).inv) ≫ x) e₁).trans
      ((comb e₂ e₃ e₄ e₅).trans ?_)
    have fin : ∀ {X X' Y Y' V V' : C} (a : X ≅ Y ⊗ V) (b : X' ≅ Y' ⊗ V) (f : X ⟶ X')
        (n : 𝟙_ C ⟶ V ⊗ V') (d : V ⊗ V' ⟶ 𝟙_ C),
        ((ρ_ Y).inv ≫ Y ◁ n ≫ (α_ Y V V').inv ≫ (a.inv ⊗ₘ (ρ_ V').inv)) ≫ f ▷ (V' ⊗ 𝟙_ C) ≫
          (b.hom ⊗ₘ (ρ_ V').hom) ≫ (α_ Y' V V').hom ≫ Y' ◁ d ≫ (ρ_ Y').hom =
        (ρ_ Y).inv ≫ Y ◁ n ≫ (α_ Y V V').inv ≫ (a.inv ≫ f ≫ b.hom) ▷ V' ≫ (α_ Y' V V').hom ≫
          Y' ◁ d ≫ (ρ_ Y').hom := by
      intros
      monoidal
    exact fin _ _ _ _ _
  exact key _ hw

/-- The right partial trace over the unit object is the trace. -/
theorem rightPartialTrace_unit_left {X : C} (f : 𝟙_ C ⊗ X ⟶ 𝟙_ C ⊗ X) :
    ModifiedTrace.rightPartialTrace θ X f =
      TensorCat.ribbonTrace θ ((λ_ X).inv ≫ f ≫ (λ_ X).hom) := by
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation]
  dsimp only [ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]
  monoidal

/-- The trace of an endomorphism of the unit object is this endomorphism. -/
theorem ribbonTrace_unit (hθ : TensorCat.IsTwist θ) (f : 𝟙_ C ⟶ 𝟙_ C) :
    TensorCat.ribbonTrace θ f = f := by
  have h := (rightPartialTrace_unit_left θ _).symm.trans
    (ModifiedTrace.rightPartialTrace_unit hθ f)
  simpa [unitors_equal, unitors_inv_equal] using h

theorem dualEnds_append (s t : List (TangleEnd I)) :
    dualEnds (s ++ t) = dualEnds t ++ dualEnds s := by
  simp [dualEnds]

theorem map_whisker (p q p' q' : List (TangleEnd I)) (w : List (SimpleTangle I K)) :
    (w.map (Layer.whisker p q)).map (Layer.whisker p' q') =
      w.map (Layer.whisker (p' ++ p) (q ++ q')) := by
  simp [Layer.whisker]

theorem cupsWord_append (s t : List (TangleEnd I)) : (cupsWord (s ++ t) : List (SimpleTangle I K)) =
    cupsWord s ++ (cupsWord t).map (Layer.whisker s (dualEnds s)) := by
  induction s with
  | nil => exact ((List.map_congr_left fun l _ => by simp [Layer.whisker, dualEnds]).trans
      (List.map_id _)).symm
  | cons a s ih => simp [cupsWord, ih, map_whisker, dualEnds_cons, -List.map_map]

theorem capsWord_append (s t : List (TangleEnd I)) : (capsWord (s ++ t) : List (SimpleTangle I K)) =
    (capsWord s).map (Layer.whisker (dualEnds t) t) ++ capsWord t := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [capsWord, ih, Layer.whisker, dualEnds_append]

/-- The strands of `s ++ p` are closed when first those of `p` and then those of `s` are closed. -/
theorem rightClosure_append (p : List (TangleEnd I)) (T : SlicedTangle bot top (s ++ p) (s ++ p)) :
    rightClosure T = rightClosure (partialRightClosure p T) := by
  refine Subtype.ext ?_
  simp only [rightClosure, partialRightClosure, comp, copy, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, nestedCups, nestedCaps, dualEnds_append, cupsWord_append,
    capsWord_append, dualEnds_dualEnds, List.map_append, map_whisker, List.append_assoc,
    List.nil_append, List.append_nil]

/-- **The value of a closed diagram is the trace of the value of the diagram**, when the strands run
upwards at the ends of the diagram. -/
theorem evaluation_rightClosure (hθ : TensorCat.IsTwist θ) (hs : ∀ a ∈ s, a.2 = true)
    (T : SlicedTangle bot top s s) :
    (rightClosure T).evaluation θ F G = TensorCat.ribbonTrace θ (T.evaluation θ F G) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine Eq.trans ?_ (ribbonTrace_unit θ hθ _).symm
    refine congrArg (fun T' : SlicedTangle bot top [] [] => T'.evaluation θ F G) (Subtype.ext ?_)
    have h : ∀ w : List (SimpleTangle I K), w.map (Layer.whisker [] []) = w := fun w =>
      (List.map_congr_left fun l _ => by simp [Layer.whisker]).trans (List.map_id _)
    simp [rightClosure, partialRightClosure, comp, copy, SlicedTangle.whiskerLeft,
      SlicedTangle.whiskerRight, nestedCups, nestedCaps, cupsWord, capsWord, dualEnds, h]
  | append_singleton s a ih =>
    obtain ⟨i, b⟩ := a
    obtain rfl : b = true := hs (i, b) (by simp)
    rw [rightClosure_append, ih (fun a ha => hs a (by simp [ha])), evaluation_partialRightClosure]
    exact (TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ _).symm.trans
      (TensorCat.ribbonTrace_conj θ _ _)

end Published3.ClosureValue
