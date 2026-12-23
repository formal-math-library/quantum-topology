/-
Induction on the paragraphs between two fixed words.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# Induction on paragraphs between two fixed words

A property of 2-cells between the values of sentences from a word `x` to a word `y` that is kept
by vertical composition and holds of the values of coherence paragraphs holds of the values of all
paragraphs from `x` to `y` as soon as it holds of every generating 2-morphism in every context.
A context is what surrounds a part of a sentence: sentences composed before and after it, and
sentences tensored to the left and to the right of it.  Horizontal composites and tensor products
need no hypothesis of their own, each being a vertical composite of two whiskerings.

## Main definitions

* `ShortProofs.TuraevViroExtended.Context`: the contexts.

## Main results

* `ShortProofs.TuraevViroExtended.paragraph_induction`: the induction.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}

/-- What surrounds a part from `a` to `b` of a sentence from `x` to `y`. -/
inductive Context (G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u)
    (x y : FreeMonoidalCategory G₀) : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u
  /-- The part is the whole sentence. -/
  | hole : Context G₁ x y x y
  /-- The part follows the sentence `h`. -/
  | after {a b c : FreeMonoidalCategory G₀} (h : BinarySentence G₁ a b)
      (K : Context G₁ x y a c) : Context G₁ x y b c
  /-- The part is followed by the sentence `h`. -/
  | before {a b c : FreeMonoidalCategory G₀} (h : BinarySentence G₁ b c)
      (K : Context G₁ x y a c) : Context G₁ x y a b
  /-- The part has the sentence `h` to its left in a tensor product. -/
  | rightOf {a b a' b' : FreeMonoidalCategory G₀} (h : BinarySentence G₁ a b)
      (K : Context G₁ x y (a.tensor a') (b.tensor b')) : Context G₁ x y a' b'
  /-- The part has the sentence `h` to its right in a tensor product. -/
  | leftOf {a b a' b' : FreeMonoidalCategory G₀} (h : BinarySentence G₁ a' b')
      (K : Context G₁ x y (a.tensor a') (b.tensor b')) : Context G₁ x y a b

variable {x y : FreeMonoidalCategory G₀}

namespace Context

/-- The sentence made of a context and a part. -/
def plug : ∀ {a b : FreeMonoidalCategory G₀}, Context G₁ x y a b → BinarySentence G₁ a b →
    BinarySentence G₁ x y
  | _, _, .hole, f => f
  | _, _, .after h K, f => K.plug (f.comp h)
  | _, _, .before h K, f => K.plug (h.comp f)
  | _, _, .rightOf h K, f => K.plug (h.tensor f)
  | _, _, .leftOf h K, f => K.plug (f.tensor h)

variable (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- A 2-cell between the values of two parts, carried into a context. -/
def map : ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
    {f g : BinarySentence G₁ a b}, (N.evalSentence o m f ⟶ N.evalSentence o m g) →
      (N.evalSentence o m (K.plug f) ⟶ N.evalSentence o m (K.plug g))
  | _, _, .hole, _, _, η => η
  | _, _, .after h K, _, _, η => map K (N.evalSentence o m h ◁ η)
  | _, _, .before h K, _, _, η => map K (η ▷ N.evalSentence o m h)
  | _, _, .rightOf h K, _, _, η =>
    map K (tensorMap₂ N.monoidal.tensor (𝟙 (N.evalSentence o m h)) η)
  | _, _, .leftOf h K, _, _, η =>
    map K (tensorMap₂ N.monoidal.tensor η (𝟙 (N.evalSentence o m h)))

/-- Carrying into a context keeps vertical composition. -/
theorem map_comp : ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
    {f g h : BinarySentence G₁ a b} (η : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (θ : N.evalSentence o m g ⟶ N.evalSentence o m h),
    K.map N o m (η ≫ θ) = K.map N o m η ≫ K.map N o m θ
  | _, _, .hole, _, _, _, _, _ => rfl
  | _, _, .after _ K, _, _, _, η, θ =>
    (congrArg (map N o m K) (Bicategory.whiskerLeft_comp _ η θ)).trans (map_comp K _ _)
  | _, _, .before _ K, _, _, _, η, θ =>
    (congrArg (map N o m K) (Bicategory.comp_whiskerRight η θ _)).trans (map_comp K _ _)
  | _, _, .rightOf _ K, _, _, _, η, θ =>
    (congrArg (map N o m K)
      ((congrArg (tensorMap₂ N.monoidal.tensor · (η ≫ θ)) (Category.id_comp _).symm).trans
        (tensorMap₂_comp _ _ _ η θ))).trans (map_comp K _ _)
  | _, _, .leftOf _ K, _, _, _, η, θ =>
    (congrArg (map N o m K)
      ((congrArg (tensorMap₂ N.monoidal.tensor (η ≫ θ)) (Category.id_comp _).symm).trans
        (tensorMap₂_comp _ η θ _ _))).trans (map_comp K _ _)

end Context

section

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

/-- The value of a coherence paragraph carried into a context is the value of a coherence
paragraph. -/
theorem exists_isCoherence_paragraph_map : ∀ {a b : FreeMonoidalCategory G₀}
    (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    p.IsCoherence → ∃ q : Paragraph G₂ (K.plug f) (K.plug g), q.IsCoherence ∧
      N.evalParagraph o m t q = K.map N o m (N.evalParagraph o m t p)
  | _, _, .hole, _, _, p, hp => ⟨p, hp, rfl⟩
  | _, _, .after h K, _, _, p, hp => by
    obtain ⟨q, hq, hqp⟩ := exists_isCoherence_paragraph_map K (p.whiskerRight h) ⟨hp, trivial⟩
    refine ⟨q, hq, hqp.trans (congrArg (K.map N o m) ?_)⟩
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.id_comp _
  | _, _, .before h K, _, _, p, hp => by
    obtain ⟨q, hq, hqp⟩ := exists_isCoherence_paragraph_map K (p.whiskerLeft h) ⟨trivial, hp⟩
    refine ⟨q, hq, hqp.trans (congrArg (K.map N o m) ?_)⟩
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.comp_id _
  | _, _, .rightOf h K, _, _, p, hp => by
    obtain ⟨q, hq, hqp⟩ :=
      exists_isCoherence_paragraph_map K ((Paragraph.idCell h).tensor p) ⟨trivial, hp⟩
    exact ⟨q, hq, hqp⟩
  | _, _, .leftOf h K, _, _, p, hp => by
    obtain ⟨q, hq, hqp⟩ :=
      exists_isCoherence_paragraph_map K (p.tensor (Paragraph.idCell h)) ⟨hp, trivial⟩
    exact ⟨q, hq, hqp⟩

variable
  {E : ∀ f g : BinarySentence G₁ x y, (N.evalSentence o m f ⟶ N.evalSentence o m g) → Prop}
  (hcoh : ∀ (f g : BinarySentence G₁ x y) (p : Paragraph G₂ f g), p.IsCoherence →
    E f g (N.evalParagraph o m t p))
  (hgen : ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
    {f g : BinarySentence G₁ a b} (e : G₂ f g), E (K.plug f) (K.plug g) (K.map N o m (t e)))
  (hcomp : ∀ (f g h : BinarySentence G₁ x y) (η : N.evalSentence o m f ⟶ N.evalSentence o m g)
    (θ : N.evalSentence o m g ⟶ N.evalSentence o m h), E f g η → E g h θ → E f h (η ≫ θ))

include hcoh hgen hcomp

set_option linter.unusedSectionVars false in
mutual

/-- The value of a paragraph in every context has the property. -/
theorem context_paragraph : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) (K : Context G₁ x y a b),
      E (K.plug f) (K.plug g) (K.map N o m (N.evalParagraph o m t p))
  | _, _, _, _, .single e, K => by
    simpa only [SymMonBicat.evalParagraphOf] using context_atom e K
  | _, _, _, _, .cons e p, K => by
    simp only [SymMonBicat.evalParagraphOf]
    refine (congrArg (E _ _) (Context.map_comp N o m K _ _)).mpr ?_
    exact hcomp _ _ _ _ _ (context_paragraph p K) (context_atom e K)

/-- The value of an atom in every context has the property. -/
theorem context_atom : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (e : Paragraph.Atom G₂ f g) (K : Context G₁ x y a b),
      E (K.plug f) (K.plug g)
        (K.map N o m (N.evalAtomOf o (fun _ => 𝟙 _) m (fun z => N.evalSymbol₂ o m z) t e))
  | _, _, _, _, .word (.gen e), K => by
    simpa only [SymMonBicat.evalAtomOf] using hgen K e
  | _, _, _, _, .word (.sym z), K => by
    obtain ⟨q, hq, hqz⟩ := exists_isCoherence_paragraph_map K (t := t) (Paragraph.ofSym z) trivial
    have := hcoh _ _ q hq
    rw [hqz] at this
    simpa only [SymMonBicat.evalParagraphOf] using this
  | _, _, _, _, .word (.symInv z), K => by
    obtain ⟨q, hq, hqz⟩ :=
      exists_isCoherence_paragraph_map K (t := t) (Paragraph.ofSymInv z) trivial
    have := hcoh _ _ q hq
    rw [hqz] at this
    simpa only [SymMonBicat.evalParagraphOf] using this
  | _, _, _, _, .hcomp (f := f) (g := g) (f' := f') (g' := g') p p', K =>
    (congrArg (E _ _) (Context.map_comp N o m K (f := f.comp f') (g := f.comp g') (h := g.comp g')
      (N.evalParagraph o m t p' ▷ N.evalSentence o m f)
      (N.evalSentence o m g' ◁ N.evalParagraph o m t p))).mpr
      (hcomp _ _ _ _ _ (context_paragraph p' (.before f K))
        (context_paragraph p (.after g' K)))
  | _, _, _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') p p', K =>
    have h : tensorMap₂ N.monoidal.tensor (N.evalParagraph o m t p) (N.evalParagraph o m t p') =
        tensorMap₂ N.monoidal.tensor (N.evalParagraph o m t p) (𝟙 (N.evalSentence o m f')) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 (N.evalSentence o m g)) (N.evalParagraph o m t p') :=
      (congrArg₂ (tensorMap₂ N.monoidal.tensor) (Category.comp_id _).symm
        (Category.id_comp _).symm).trans (tensorMap₂_comp _ _ _ _ _)
    (congrArg (E _ _) ((congrArg (K.map N o m) h).trans
      (Context.map_comp N o m K (f := f.tensor f') (g := g.tensor f') (h := g.tensor g')
        (tensorMap₂ N.monoidal.tensor (N.evalParagraph o m t p) (𝟙 (N.evalSentence o m f')))
        (tensorMap₂ N.monoidal.tensor (𝟙 (N.evalSentence o m g))
          (N.evalParagraph o m t p'))))).mpr
      (hcomp _ _ _ _ _ (context_paragraph p (.leftOf f' K))
        (context_paragraph p' (.rightOf g K)))

end

/-- **Induction on paragraphs.**  A property of 2-cells between values of sentences from `x` to
`y` which holds of the values of coherence paragraphs, of the generators in contexts, and is kept
by vertical composition holds of the value of every paragraph. -/
theorem paragraph_induction {f g : BinarySentence G₁ x y} (p : Paragraph G₂ f g) :
    E f g (N.evalParagraph o m t p) :=
  context_paragraph hcoh hgen hcomp p .hole

omit hcoh hgen hcomp in
/-- **Induction on all 2-cells.**  Let `A` and `B` be the values of the words `x` and `y`, every
2-cell between values of sentences from `x` to `y` be the value of a paragraph, and every 1-cell
from `A` to `B` be isomorphic to the value of a sentence by an isomorphism which has the property
with its inverse.  A property kept by vertical composition then holds of every 2-cell from `A` to
`B` as soon as it holds of the values of coherence paragraphs and of the generators in every
context. -/
theorem induction_of_iso {A B : N.carrier} (hA : N.evalWord o x = A) (hB : N.evalWord o y = B)
    {E : ∀ f g : A ⟶ B, (f ⟶ g) → Prop}
    (hfull : ∀ (s s' : BinarySentence G₁ x y) (η : N.evalSentence o m s ⟶ N.evalSentence o m s'),
      ∃ p : Paragraph G₂ s s', N.evalParagraph o m t p = η)
    (hcomp : ∀ (f g h : A ⟶ B) (η : f ⟶ g) (θ : g ⟶ h), E f g η → E g h θ → E f h (η ≫ θ))
    (hcoh : ∀ (s s' : BinarySentence G₁ x y) (p : Paragraph G₂ s s'), p.IsCoherence →
      ∀ (f g : A ⟶ B) (η : f ⟶ g), f ≍ N.evalSentence o m s → g ≍ N.evalSentence o m s' →
        η ≍ N.evalParagraph o m t p → E f g η)
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
      {s s' : BinarySentence G₁ a b} (e : G₂ s s') (f g : A ⟶ B) (η : f ⟶ g),
        f ≍ N.evalSentence o m (K.plug s) → g ≍ N.evalSentence o m (K.plug s') →
          η ≍ K.map N o m (t e) → E f g η)
    (hiso : ∀ f : A ⟶ B, ∃ (s : BinarySentence G₁ x y) (g : A ⟶ B),
      g ≍ N.evalSentence o m s ∧ ∃ i : g ≅ f, E g f i.hom ∧ E f g i.inv)
    (f g : A ⟶ B) (η : f ⟶ g) : E f g η := by
  subst hA hB
  obtain ⟨s, f', hf, i, -, hi⟩ := hiso f
  obtain ⟨s', g', hg, j, hj, -⟩ := hiso g
  cases hf
  cases hg
  obtain ⟨p, hp⟩ := hfull s s' (i.hom ≫ η ≫ j.inv)
  have hmid : E _ _ (i.hom ≫ η ≫ j.inv) := hp ▸ paragraph_induction
    (E := fun u v θ => E (N.evalSentence o m u) (N.evalSentence o m v) θ)
    (fun u v q hq => hcoh u v q hq _ _ _ HEq.rfl HEq.rfl HEq.rfl)
    (fun K _ _ e => hgen K e _ _ _ HEq.rfl HEq.rfl HEq.rfl)
    (fun u v w η' θ' => hcomp _ _ _ η' θ') p
  have h := hcomp _ _ _ _ _ hi (hcomp _ _ _ _ _ hmid hj)
  simpa using h

end

end ShortProofs.TuraevViroExtended
