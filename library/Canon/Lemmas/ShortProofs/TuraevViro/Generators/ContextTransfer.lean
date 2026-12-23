/-
Coherent conjugacy of contexts, carried from the free bicategory to every model.
-/
import Canon.Lemmas.BordismPresentation.Universal.Coordinates
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.NormalForm

/-!
# Conjugate contexts in all models at once

A paragraph in a context is again a paragraph, and the value of a paragraph of structure symbols
does not depend on the values of the generating 2-morphisms.  Operations made of contexts that are
coherently conjugate in the bicategory free on a computad are conjugate in every model, by the
values of the same coherence paragraphs; so one calculation serves two models at the same time.

## Main definitions

* `ShortProofs.TuraevViroExtended.Context.paragraph`: a paragraph in a context.
* `ShortProofs.TuraevViroExtended.freeOf`: the presentation without relations on given generators.

## Main results

* `ShortProofs.TuraevViroExtended.evalParagraph_eq_of_isCoherence`: the independence.
* `ShortProofs.TuraevViroExtended.exists_paragraphs_of_conj`,
  `ShortProofs.TuraevViroExtended.map_eq_of_isConjugation`: the transfer.
* `ShortProofs.TuraevViroExtended.Context.exists_conjugation_normal`: the normal form in all
  models at once.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {x y a b : FreeMonoidalCategory G₀}

/-- A paragraph in a context. -/
def Context.paragraph : ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b)
    {f g : BinarySentence G₁ a b}, Paragraph G₂ f g → Paragraph G₂ (K.plug f) (K.plug g)
  | _, _, .hole, _, _, p => p
  | _, _, .after h K, _, _, p => K.paragraph (p.whiskerRight h)
  | _, _, .before h K, _, _, p => K.paragraph (p.whiskerLeft h)
  | _, _, .rightOf h K, _, _, p => K.paragraph ((Paragraph.idCell h).tensor p)
  | _, _, .leftOf h K, _, _, p => K.paragraph (p.tensor (Paragraph.idCell h))

/-- The value of a paragraph in a context is the value carried into the context. -/
theorem Context.evalParagraph_paragraph (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)) :
    ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
      (p : Paragraph G₂ f g),
      N.evalParagraph o m t (K.paragraph p) = K.map N o m (N.evalParagraph o m t p)
  | _, _, .hole, _, _, _ => rfl
  | _, _, .after h K, _, _, p => by
    refine (Context.evalParagraph_paragraph N o m t K (p.whiskerRight h)).trans
      (congrArg (K.map N o m) ?_)
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.id_comp _
  | _, _, .before h K, _, _, p => by
    refine (Context.evalParagraph_paragraph N o m t K (p.whiskerLeft h)).trans
      (congrArg (K.map N o m) ?_)
    simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]
    exact Category.comp_id _
  | _, _, .rightOf h K, _, _, p =>
    Context.evalParagraph_paragraph N o m t K ((Paragraph.idCell h).tensor p)
  | _, _, .leftOf h K, _, _, p =>
    Context.evalParagraph_paragraph N o m t K (p.tensor (Paragraph.idCell h))

/-- A coherence paragraph in a context is one. -/
theorem Context.isCoherence_paragraph :
    ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
      (p : Paragraph G₂ f g), p.IsCoherence → (K.paragraph p).IsCoherence
  | _, _, .hole, _, _, _, hp => hp
  | _, _, .after h K, _, _, p, hp =>
    Context.isCoherence_paragraph K (p.whiskerRight h) ⟨hp, trivial⟩
  | _, _, .before h K, _, _, p, hp =>
    Context.isCoherence_paragraph K (p.whiskerLeft h) ⟨trivial, hp⟩
  | _, _, .rightOf h K, _, _, p, hp =>
    Context.isCoherence_paragraph K ((Paragraph.idCell h).tensor p) ⟨trivial, hp⟩
  | _, _, .leftOf h K, _, _, p, hp =>
    Context.isCoherence_paragraph K (p.tensor (Paragraph.idCell h)) ⟨hp, trivial⟩

/-- The value of a paragraph in a context between two paragraphs. -/
theorem Context.evalParagraph_append_paragraph (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g))
    (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b} {s s' : BinarySentence G₁ x y}
    (P : Paragraph G₂ f g) (p : Paragraph G₂ s (K.plug f)) (q : Paragraph G₂ (K.plug g) s') :
    N.evalParagraph o m t (q.append ((K.paragraph P).append p)) =
      N.evalParagraph o m t p ≫ K.map N o m (N.evalParagraph o m t P) ≫
        N.evalParagraph o m t q := by
  rw [SymMonBicat.evalParagraph_append, SymMonBicat.evalParagraph_append,
    Context.evalParagraph_paragraph, Category.assoc]

/-- The presentation on given generators without relations. -/
abbrev freeOf (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u) : SymmetricMonoidalPresentation.{u} where
  gen₀ := G₀
  gen₁ := G₁
  gen₂ := G₂
  rel _ _ := False

/-- The generators with one more between the sentences `f₀` and `g₀`. -/
inductive WithGenerator (G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u) {a₀ b₀ : FreeMonoidalCategory G₀}
    (f₀ g₀ : BinarySentence G₁ a₀ b₀) : ∀ {a b : FreeMonoidalCategory G₀},
      BinarySentence G₁ a b → BinarySentence G₁ a b → Type u
  /-- A given generator. -/
  | old {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g) :
      WithGenerator G₂ f₀ g₀ f g
  /-- The further generator. -/
  | new : WithGenerator G₂ f₀ g₀ f₀ g₀

section Change

variable {H₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
  BinarySentence G₁ a b → Type u}

mutual

/-- A coherence paragraph on other generators as the same composite of structure symbols on the
given ones. -/
def coherencePart : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph H₂ f g), p.IsCoherence → Paragraph G₂ f g
  | _, _, _, _, .single x, hp => .single (coherenceAtomPart x hp)
  | _, _, _, _, .cons x p, hp => .cons (coherenceAtomPart x hp.1) (coherencePart p hp.2)

/-- The same for a paragraph that is not a concatenation. -/
def coherenceAtomPart : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom H₂ f g), (Paragraph.single x).IsCoherence → Paragraph.Atom G₂ f g
  | _, _, _, _, .word (.gen _), hp => hp.elim
  | _, _, _, _, .word (.sym z), _ => .word (.sym z)
  | _, _, _, _, .word (.symInv z), _ => .word (.symInv z)
  | _, _, _, _, .hcomp p q, hp => .hcomp (coherencePart p hp.1) (coherencePart q hp.2)
  | _, _, _, _, .tensor p q, hp => .tensor (coherencePart p hp.1) (coherencePart q hp.2)

end

mutual

/-- The composite of structure symbols is a coherence paragraph. -/
theorem isCoherence_coherencePart : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph H₂ f g) (hp : p.IsCoherence),
      (coherencePart (G₂ := G₂) p hp).IsCoherence
  | _, _, _, _, .single x, hp => isCoherence_coherenceAtomPart x hp
  | _, _, _, _, .cons x p, hp =>
    ⟨isCoherence_coherenceAtomPart x hp.1, isCoherence_coherencePart p hp.2⟩

/-- The same for a paragraph that is not a concatenation. -/
theorem isCoherence_coherenceAtomPart : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom H₂ f g)
      (hp : (Paragraph.single x).IsCoherence),
      (Paragraph.single (coherenceAtomPart (G₂ := G₂) x hp)).IsCoherence
  | _, _, _, _, .word (.gen _), hp => hp.elim
  | _, _, _, _, .word (.sym _), _ => trivial
  | _, _, _, _, .word (.symInv _), _ => trivial
  | _, _, _, _, .hcomp p q, hp =>
    ⟨isCoherence_coherencePart p hp.1, isCoherence_coherencePart q hp.2⟩
  | _, _, _, _, .tensor p q, hp =>
    ⟨isCoherence_coherencePart p hp.1, isCoherence_coherencePart q hp.2⟩

end

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))
  (t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, H₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

mutual

/-- The composite of structure symbols has the value of the coherence paragraph. -/
theorem evalParagraph_coherencePart : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph H₂ f g) (hp : p.IsCoherence),
      N.evalParagraph o m t (coherencePart p hp) = N.evalParagraph o m t' p
  | _, _, _, _, .single x, hp => evalAtom_coherenceAtomPart x hp
  | _, _, _, _, .cons x p, hp => by
    simp only [coherencePart, SymMonBicat.evalParagraphOf]
    exact congrArg₂ (· ≫ ·) (evalParagraph_coherencePart p hp.2)
      (evalAtom_coherenceAtomPart x hp.1)

/-- The same for a paragraph that is not a concatenation. -/
theorem evalAtom_coherenceAtomPart : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom H₂ f g)
      (hp : (Paragraph.single x).IsCoherence),
      N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t (coherenceAtomPart x hp) =
        N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t' x
  | _, _, _, _, .word (.gen _), hp => hp.elim
  | _, _, _, _, .word (.sym _), _ => rfl
  | _, _, _, _, .word (.symInv _), _ => rfl
  | _, _, _, _, .hcomp p q, hp =>
    congrArg₂ (fun u v => u ▷ _ ≫ _ ◁ v) (evalParagraph_coherencePart q hp.2)
      (evalParagraph_coherencePart p hp.1)
  | _, _, _, _, .tensor p q, hp =>
    congrArg₂ (tensorMap₂ N.monoidal.tensor) (evalParagraph_coherencePart p hp.1)
      (evalParagraph_coherencePart q hp.2)

end

end Change

/-- The value of a coherence paragraph does not depend on the values of the generating
2-morphisms. -/
theorem evalParagraph_eq_of_isCoherence {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
    {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
    (t t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g))
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (hp : p.IsCoherence) :
    N.evalParagraph o m t p = N.evalParagraph o m t' p :=
  (evalParagraph_coherencePart (G₂ := G₂) t t p hp).symm.trans
    (evalParagraph_coherencePart (G₂ := G₂) t t' p hp)

/-- The paragraphs `p` and `q` conjugate the context `K` to `K'` in the free bicategory with one
generator in the place of the part. -/
def IsConjugation {f g : BinarySentence G₁ a b} (K K' : Context G₁ x y a b)
    (p : Paragraph (WithGenerator G₂ f g) (K.plug f) (K'.plug f))
    (q : Paragraph (WithGenerator G₂ f g) (K'.plug g) (K.plug g)) : Prop :=
  (freeOf (WithGenerator G₂ f g)).freeModel.paragraph
      (K.paragraph (Paragraph.ofGen WithGenerator.new)) =
    (freeOf (WithGenerator G₂ f g)).freeModel.paragraph
      (q.append ((K'.paragraph (Paragraph.ofGen WithGenerator.new)).append p))

/-- In every model a conjugation of contexts carries every 2-cell in the place of the part. -/
theorem map_eq_of_isConjugation {f g : BinarySentence G₁ a b} {K K' : Context G₁ x y a b}
    {p : Paragraph (WithGenerator G₂ f g) (K.plug f) (K'.plug f)}
    {q : Paragraph (WithGenerator G₂ f g) (K'.plug g) (K.plug g)}
    (hp : p.IsCoherence) (hq : q.IsCoherence) (h : IsConjugation K K' p q)
    (N : SymMonBicat.{w, v, u₁}) (o : G₀ → N.carrier)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g))
    (η : N.evalSentence o m f ⟶ N.evalSentence o m g) :
    K.map N o m η = N.evalParagraph o m t (coherencePart p hp) ≫ K'.map N o m η ≫
      N.evalParagraph o m t (coherencePart q hq) := by
  let t' : ∀ {a' b' : FreeMonoidalCategory G₀} {f' g' : BinarySentence G₁ a' b'},
      WithGenerator G₂ f g f' g' → (N.evalSentence o m f' ⟶ N.evalSentence o m g') :=
    fun e => match e with
      | .old e => t e
      | .new => η
  let ψ : (freeOf (WithGenerator G₂ f g)).Model N :=
    { obj := o, hom := fun e => m e, hom₂ := fun e => t' e, rel_eq := fun _ _ hr => hr.elim }
  have hN := ψ.eq_of_freeRel
    (((freeOf (WithGenerator G₂ f g)).tautModel_paragraph_eq_iff _ _ _ _).1 h)
  refine ((K.evalParagraph_paragraph N o m t' (Paragraph.ofGen WithGenerator.new)).symm.trans
    (hN.trans (K'.evalParagraph_append_paragraph N o m t' _ p q))).trans ?_
  exact congrArg₂ (fun u v => u ≫ _ ≫ v) (evalParagraph_coherencePart t t' p hp).symm
    (evalParagraph_coherencePart t t' q hq).symm

/-- Contexts coherently conjugate in the free bicategory with one generator in the place of the
part have a conjugation by coherence paragraphs. -/
theorem exists_paragraphs_of_conj {f g : BinarySentence G₁ a b} {K K' : Context G₁ x y a b}
    (h : PartOperation.Conj (N := (freeOf (WithGenerator G₂ f g)).freeQuotient)
      (o := (freeOf (WithGenerator G₂ f g)).freeModel.obj)
      (m := fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom e)
      (fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom₂ e) K.op K'.op) :
    ∃ (p : Paragraph (WithGenerator G₂ f g) (K.plug f) (K'.plug f))
      (q : Paragraph (WithGenerator G₂ f g) (K'.plug g) (K.plug g)),
      p.IsCoherence ∧ q.IsCoherence ∧ IsConjugation K K' p q := by
  obtain ⟨φ, hφ, hn⟩ := h
  obtain ⟨p, hp, hp'⟩ := (hφ f).1
  obtain ⟨q, hq, hq'⟩ := (hφ g).2
  refine ⟨p, q, hp, hq, (K.evalParagraph_paragraph _ _ _ _ _).trans
    (.trans ?_ (K'.evalParagraph_append_paragraph _ _ _ _ _ p q).symm)⟩
  refine .trans ?_ (congrArg₂ (fun u v => u ≫ _ ≫ v) hp'.symm hq'.symm)
  exact ((Iso.eq_comp_inv _).2 (hn _)).trans (Category.assoc _ _ _)

/-- **The normal form in all models at once.** -/
theorem Context.exists_conjugation_normal (K : Context G₁ x y a b) (f g : BinarySentence G₁ a b) :
    ∃ (c : FreeMonoidalCategory G₀) (l : BinarySentence G₁ x (a.tensor c))
      (r : BinarySentence G₁ (b.tensor c) y)
      (p : Paragraph (WithGenerator G₂ f g) (K.plug f) ((Context.normal c l r).plug f))
      (q : Paragraph (WithGenerator G₂ f g) ((Context.normal c l r).plug g) (K.plug g)),
      p.IsCoherence ∧ q.IsCoherence ∧ IsConjugation K (Context.normal c l r) p q := by
  obtain ⟨c, l, r, h⟩ := K.exists_conj_normal
    (t := fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom₂ e)
    (N := (freeOf (WithGenerator G₂ f g)).freeQuotient)
    (o := (freeOf (WithGenerator G₂ f g)).freeModel.obj)
    (m := fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom e)
  exact ⟨c, l, r, exists_paragraphs_of_conj h⟩

end ShortProofs.TuraevViroExtended
