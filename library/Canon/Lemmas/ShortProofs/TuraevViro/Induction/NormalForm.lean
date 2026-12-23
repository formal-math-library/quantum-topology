/-
Every context is coherently conjugate to one of a normal form.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.Conjugation

/-!
# The normal form of a context

Every context is, up to coherence isomorphisms natural in the part, the part tensored with one
identity, followed by one sentence and following one sentence.  So a property of 2-cells kept by
composition holds of the values of all paragraphs once it holds of the coherence paragraphs and
of the generators in contexts of this form.

## Main definitions

* `ShortProofs.TuraevViroExtended.Context.normal`: the contexts of normal form.

## Main results

* `ShortProofs.TuraevViroExtended.Context.exists_conj_normal`: the normal form.
* `ShortProofs.TuraevViroExtended.Context.map_property_of_normal`: a property that holds of a
  2-cell in normal contexts holds of it in all.
* `ShortProofs.TuraevViroExtended.induction_of_iso_of_normal`: generators in normal contexts
  suffice for the induction on all 2-cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {x y a b c a' b' : FreeMonoidalCategory G₀}

/-- The context in which the part is tensored with the identity of the word `c`, follows `l` and
is followed by `r`. -/
def Context.normal (c : FreeMonoidalCategory G₀) (l : BinarySentence G₁ x (a.tensor c))
    (r : BinarySentence G₁ (b.tensor c) y) : Context G₁ x y a b :=
  .leftOf (BinarySentence.id c) (.after l (.before r .hole))

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}

namespace PartOperation

/-- A normal context around a part which follows `h` is a normal context. -/
theorem conj_afterSentence_normal (h : BinarySentence G₁ a' a)
    (l : BinarySentence G₁ x (a'.tensor c)) (r : BinarySentence G₁ (b.tensor c) y) :
    Conj t ((afterSentence (N := N) (o := o) (m := m) (b := b) h).andThen
        (Context.normal c l r).op)
      (Context.normal c ((h.tensor (.id c)).comp l) r).op := by
  have h₁ : Conj t
      ((afterSentence (N := N) (o := o) (m := m) (b := b) h).andThen
        (tensorRight (BinarySentence.id c)))
      ((tensorRight (BinarySentence.id c)).andThen (afterSentence (h.tensor (.id c)))) :=
    ((conj_tensorRight (IsCoherenceIso.symbol (.rightUnitComp (.id c))).symm).precomp
      (afterSentence h)).trans (conj_tensorComp h (.id c) (.id c)).symm
  exact (h₁.context (.after l (.before r .hole))).trans
    (((conj_assocAfter (h.tensor (.id c)) l).context (.before r .hole)).precomp
      (tensorRight (BinarySentence.id c)))

/-- A normal context around a part which is followed by `h` is a normal context. -/
theorem conj_thenSentence_normal (h : BinarySentence G₁ b b')
    (l : BinarySentence G₁ x (a.tensor c)) (r : BinarySentence G₁ (b'.tensor c) y) :
    Conj t ((thenSentence (N := N) (o := o) (m := m) (a := a) h).andThen
        (Context.normal c l r).op)
      (Context.normal c l (r.comp (h.tensor (.id c)))).op := by
  have h₁ : Conj t
      ((thenSentence (N := N) (o := o) (m := m) (a := a) h).andThen
        (tensorRight (BinarySentence.id c)))
      ((tensorRight (BinarySentence.id c)).andThen (thenSentence (h.tensor (.id c)))) :=
    ((conj_tensorRight (IsCoherenceIso.symbol (.rightUnitComp (.id c))).symm).precomp
      (thenSentence h)).trans (conj_compTensor h (.id c) (.id c)).symm
  exact (h₁.context (.after l (.before r .hole))).trans
    ((((conj_assocMiddle (h.tensor (.id c)) l).context (.before r .hole)).precomp
      (tensorRight (BinarySentence.id c))).trans
      ((conj_assocBefore r (h.tensor (.id c))).precomp
        ((tensorRight (BinarySentence.id c)).andThen (afterSentence l))))

/-- A tensor product with a sentence on the right is a composite with a tensor product with an
identity. -/
theorem conj_tensorRight_split (h : BinarySentence G₁ a' b') :
    Conj t (tensorRight (N := N) (o := o) (m := m) (a := a) (b := b) h)
      ((tensorRight (BinarySentence.id b')).andThen
        (afterSentence ((BinarySentence.id a).tensor h))) :=
  (conj_tensorRight (IsCoherenceIso.symbol (.leftUnitComp h)).symm).trans
    ((conj_idAfter.symm.context (.leftOf ((BinarySentence.id b').comp h) .hole)).trans
      (conj_tensorComp (.id a) (.id b') h).symm)

/-- A normal context around a part with `h` to its right is a normal context. -/
theorem exists_conj_tensorRight_normal (h : BinarySentence G₁ a' b')
    (l : BinarySentence G₁ x ((a.tensor a').tensor c))
    (r : BinarySentence G₁ ((b.tensor b').tensor c) y) :
    ∃ (l' : BinarySentence G₁ x (a.tensor (b'.tensor c)))
      (r' : BinarySentence G₁ (b.tensor (b'.tensor c)) y),
      Conj t ((tensorRight (N := N) (o := o) (m := m) (a := a) (b := b) h).andThen
          (Context.normal c l r).op)
        (Context.normal (b'.tensor c) l' r').op := by
  let α : BinarySentence G₁ ((a.tensor a').tensor c) (a.tensor (a'.tensor c)) :=
    .word (.sym (.assoc a a' c))
  let β : BinarySentence G₁ ((b.tensor b').tensor c) (b.tensor (b'.tensor c)) :=
    .word (.sym (.assoc b b' c))
  let β' : BinarySentence G₁ (b.tensor (b'.tensor c)) ((b.tensor b').tensor c) :=
    .word (.symInv (.assoc b b' c))
  let i : BinarySentence G₁ (a'.tensor c) (b'.tensor c) := h.tensor (.id c)
  let B : BinarySentence G₁ (a.tensor (a'.tensor c)) (a.tensor (b'.tensor c)) :=
    (BinarySentence.id a).tensor i
  let X := (tensorRight (N := N) (o := o) (m := m) (a := a) (b := b) h).andThen
    (tensorRight (BinarySentence.id c))
  let T := tensorRight (N := N) (o := o) (m := m) (a := a) (b := b)
    (BinarySentence.id (b'.tensor c))
  refine ⟨B.comp (α.comp l), r.comp β', ?_⟩
  -- move the part to the first of the three factors
  have h₁ : Conj t X (((tensorRight i).andThen (afterSentence α)).andThen (thenSentence β')) :=
    (conj_idThen.symm.precomp X).trans
      (((conj_thenSentence (IsCoherenceIso.symbol (.unit (.assoc b b' c)))).precomp X).trans
        (((conj_assocBefore β' β).symm.precomp X).trans
          ((conj_assocNat h (.id c)).symm.context (.before β' .hole))))
  -- split off the second and third factor
  have h₂ : Conj t (((tensorRight i).andThen (afterSentence α)).andThen (thenSentence β'))
      ((T.andThen (afterSentence B)).andThen ((afterSentence α).andThen (thenSentence β'))) :=
    (conj_tensorRight_split i).context (.after α (.before β' .hole))
  -- collect what comes before and what comes after
  have h₃ : Conj t
      ((((T.andThen (afterSentence B)).andThen (afterSentence α)).andThen
        (thenSentence β')).andThen ((afterSentence l).andThen (thenSentence r)))
      ((((T.andThen (afterSentence B)).andThen (afterSentence α)).andThen
        (afterSentence l)).andThen (thenSentence (r.comp β'))) :=
    (((conj_assocMiddle β' l).context (.before r .hole)).precomp
      ((T.andThen (afterSentence B)).andThen (afterSentence α))).trans
      ((conj_assocBefore r β').precomp
        (((T.andThen (afterSentence B)).andThen (afterSentence α)).andThen (afterSentence l)))
  have h₄ : Conj t
      ((((T.andThen (afterSentence B)).andThen (afterSentence α)).andThen
        (afterSentence l)).andThen (thenSentence (r.comp β')))
      (Context.normal (b'.tensor c) (B.comp (α.comp l)) (r.comp β')).op :=
    (((conj_assocAfter α l).context (.before (r.comp β') .hole)).precomp
      (T.andThen (afterSentence B))).trans
      (((conj_assocAfter B (α.comp l)).context (.before (r.comp β') .hole)).precomp T)
  exact ((h₁.trans h₂).context (.after l (.before r .hole))).trans (h₃.trans h₄)

/-- A part with `h` to its left is the part with `h` to its right between two braidings. -/
theorem conj_tensorLeft (h : BinarySentence G₁ a' b') :
    Conj t (tensorLeft (N := N) (o := o) (m := m) (a := a) (b := b) h)
      (((tensorRight h).andThen (thenSentence (.word (.sym (.braid b b'))))).andThen
        (afterSentence (.word (.symInv (.braid a a'))))) :=
  (conj_idAfter.symm.precomp (tensorLeft h)).trans
    (((conj_afterSentence (IsCoherenceIso.symbol (.counit (.braid a a'))).symm).precomp
      (tensorLeft h)).trans
      (((conj_assocAfter (.word (.sym (.braid a a'))) (.word (.symInv (.braid a a')))).symm.precomp
        (tensorLeft h)).trans
        ((conj_braidNat h).context (.after (.word (.symInv (.braid a a'))) .hole))))

/-- A part is in the normal context of the unit word. -/
theorem conj_refl_normal :
    Conj t (PartOperation.refl (N := N) (o := o) (m := m) x y)
      (Context.normal .unit (.word (.sym (.rightUnitor x)))
        (.word (.symInv (.rightUnitor y)))).op :=
  conj_idThen.symm.trans
    ((conj_thenSentence (IsCoherenceIso.symbol (.unit (.rightUnitor y)))).trans
      ((conj_assocBefore (.word (.symInv (.rightUnitor y)))
        (.word (.sym (.rightUnitor y)))).symm.trans
        (conj_rightUnit.symm.context (.before (.word (.symInv (.rightUnitor y))) .hole))))

end PartOperation

open PartOperation

/-- **The normal form of a context.**  Every context is coherently conjugate to a normal one. -/
theorem Context.exists_conj_normal : ∀ {a b : FreeMonoidalCategory G₀}
    (K : Context G₁ x y a b), ∃ (c : FreeMonoidalCategory G₀)
      (l : BinarySentence G₁ x (a.tensor c)) (r : BinarySentence G₁ (b.tensor c) y),
      Conj t (K.op (N := N) (o := o) (m := m)) (Context.normal c l r).op
  | _, _, .hole => ⟨_, _, _, conj_refl_normal⟩
  | _, _, .after h K => by
    obtain ⟨c, l, r, hK⟩ := exists_conj_normal K
    exact ⟨c, _, _, (hK.precomp (afterSentence h)).trans (conj_afterSentence_normal h l r)⟩
  | _, _, .before h K => by
    obtain ⟨c, l, r, hK⟩ := exists_conj_normal K
    exact ⟨c, _, _, (hK.precomp (thenSentence h)).trans (conj_thenSentence_normal h l r)⟩
  | _, _, .leftOf h K => by
    obtain ⟨c, l, r, hK⟩ := exists_conj_normal K
    obtain ⟨l', r', h'⟩ := exists_conj_tensorRight_normal (t := t) (N := N) (o := o) (m := m)
      h l r
    exact ⟨_, l', r', (hK.precomp (tensorRight h)).trans h'⟩
  | _, _, .rightOf (a := a₀) (b := b₀) (a' := a₁) (b' := b₁) h K => by
    obtain ⟨c, l, r, hK⟩ := exists_conj_normal K
    let p : BinarySentence G₁ (a₀.tensor a₁) (a₁.tensor a₀) := .word (.symInv (.braid a₁ a₀))
    let q : BinarySentence G₁ (b₁.tensor b₀) (b₀.tensor b₁) := .word (.sym (.braid b₁ b₀))
    obtain ⟨l', r', h'⟩ := exists_conj_tensorRight_normal (t := t) (N := N) (o := o) (m := m)
      (a := a₁) (b := b₁) h ((p.tensor (.id c)).comp l) (r.comp (q.tensor (.id c)))
    exact ⟨_, l', r', (hK.precomp (tensorLeft h)).trans
      (((PartOperation.conj_tensorLeft h).context (Context.normal c l r)).trans
        (((conj_afterSentence_normal p l r).precomp
          ((tensorRight h).andThen (thenSentence q))).trans
          (((conj_thenSentence_normal q ((p.tensor (.id c)).comp l) r).precomp
            (tensorRight h)).trans h')))⟩

/-- A property of 2-cells between values of sentences from `x` to `y` that is kept by composition
and holds of coherence paragraphs holds of a 2-cell in every context once it holds of it in every
normal context. -/
theorem Context.map_property_of_normal
    {E : ∀ f g : BinarySentence G₁ x y, (N.evalSentence o m f ⟶ N.evalSentence o m g) → Prop}
    (hcoh : ∀ (f g : BinarySentence G₁ x y) (p : Paragraph G₂ f g), p.IsCoherence →
      E f g (N.evalParagraph o m t p))
    (hcomp : ∀ (f g h : BinarySentence G₁ x y) (η : N.evalSentence o m f ⟶ N.evalSentence o m g)
      (θ : N.evalSentence o m g ⟶ N.evalSentence o m h), E f g η → E g h θ → E f h (η ≫ θ))
    {f g : BinarySentence G₁ a b} {η : N.evalSentence o m f ⟶ N.evalSentence o m g}
    (h : ∀ (c : FreeMonoidalCategory G₀) (l : BinarySentence G₁ x (a.tensor c))
      (r : BinarySentence G₁ (b.tensor c) y),
      E _ _ ((Context.normal c l r).map N o m η))
    (K : Context G₁ x y a b) : E (K.plug f) (K.plug g) (K.map N o m η) := by
  obtain ⟨c, l, r, φ, hφ, hn⟩ := K.exists_conj_normal (t := t) (N := N) (o := o) (m := m)
  obtain ⟨p, hp, hp'⟩ := (hφ f).1
  obtain ⟨q, hq, hq'⟩ := (hφ g).2
  have h₁ : E _ _ (φ f).hom := hp' ▸ hcoh _ _ p hp
  have h₂ : E _ _ (φ g).inv := hq' ▸ hcoh _ _ q hq
  have hK : K.map N o m η = (φ f).hom ≫ (Context.normal c l r).map N o m η ≫ (φ g).inv :=
    ((Iso.eq_comp_inv _).2 (hn (f := f) (g := g) η)).trans (Category.assoc _ _ _)
  rw [hK]
  exact hcomp _ _ _ _ _ h₁ (hcomp _ _ _ _ _ (h c l r) h₂)

/-- The induction on all 2-cells, `induction_of_iso`, with the generators in normal contexts
only. -/
theorem induction_of_iso_of_normal {A B : N.carrier} (hA : N.evalWord o x = A)
    (hB : N.evalWord o y = B) {E : ∀ f g : A ⟶ B, (f ⟶ g) → Prop}
    (hfull : ∀ (s s' : BinarySentence G₁ x y) (η : N.evalSentence o m s ⟶ N.evalSentence o m s'),
      ∃ p : Paragraph G₂ s s', N.evalParagraph o m t p = η)
    (hcomp : ∀ (f g h : A ⟶ B) (η : f ⟶ g) (θ : g ⟶ h), E f g η → E g h θ → E f h (η ≫ θ))
    (hcoh : ∀ (s s' : BinarySentence G₁ x y) (p : Paragraph G₂ s s'), p.IsCoherence →
      ∀ (f g : A ⟶ B) (η : f ⟶ g), f ≍ N.evalSentence o m s → g ≍ N.evalSentence o m s' →
        η ≍ N.evalParagraph o m t p → E f g η)
    (hgen : ∀ {a b : FreeMonoidalCategory G₀} (c : FreeMonoidalCategory G₀)
      (l : BinarySentence G₁ x (a.tensor c)) (r : BinarySentence G₁ (b.tensor c) y)
      {s s' : BinarySentence G₁ a b} (e : G₂ s s') (f g : A ⟶ B) (η : f ⟶ g),
        f ≍ N.evalSentence o m ((Context.normal c l r).plug s) →
          g ≍ N.evalSentence o m ((Context.normal c l r).plug s') →
            η ≍ (Context.normal c l r).map N o m (t e) → E f g η)
    (hiso : ∀ f : A ⟶ B, ∃ (s : BinarySentence G₁ x y) (g : A ⟶ B),
      g ≍ N.evalSentence o m s ∧ ∃ i : g ≅ f, E g f i.hom ∧ E f g i.inv)
    (f g : A ⟶ B) (η : f ⟶ g) : E f g η := by
  subst hA hB
  refine induction_of_iso rfl rfl hfull hcomp hcoh (fun {a b} K {s s'} e u v θ hu hv hθ => ?_)
    hiso f g η
  cases hu
  cases hv
  cases hθ
  exact Context.map_property_of_normal
    (E := fun u v θ => E (N.evalSentence o m u) (N.evalSentence o m v) θ)
    (fun u v p hp => hcoh u v p hp _ _ _ HEq.rfl HEq.rfl HEq.rfl)
    (fun u v w η θ => hcomp _ _ _ η θ)
    (fun c l r => hgen c l r e _ _ _ HEq.rfl HEq.rfl HEq.rfl) K

end ShortProofs.TuraevViroExtended
