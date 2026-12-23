/-
Bending an object away and back is coherently conjugate to whiskering by a cusp.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Induction.NormalForm

/-!
# Bending as an operation on parts

Let `c : 1 → A ⊗ A'` and `ev : A' ⊗ A → 1` be sentences.  A part out of `z ⊗ A` is bent to one
out of `z` by tensoring with `A'` and following `bendIn`, and a part into `b ⊗ A'` is bent back by
tensoring with `A` and following with `bendOut`.  Either composite is, up to coherence
isomorphisms natural in the part, whiskering by a cusp.

## Main definitions

* `ShortProofs.TuraevViroExtended.bendIn`, `bendOut`: the two bends.

## Main results

* `PartOperation.conj_bend_bendBack`, `PartOperation.conj_bendBack_bend`: the two composites.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {A A' : FreeMonoidalCategory G₀}

/-- A circle and its partner are born to the right of `z`. -/
def bendIn (c : BinarySentence G₁ .unit (A.tensor A')) (z : FreeMonoidalCategory G₀) :
    BinarySentence G₁ z ((z.tensor A).tensor A') :=
  BinarySentence.comp (.word (.symInv (.assoc z A A')))
    (((BinarySentence.id z).tensor c).comp (.word (.sym (.rightUnitor z))))

/-- A circle and its partner die to the right of `b`. -/
def bendOut (ev : BinarySentence G₁ (A'.tensor A) .unit) (b : FreeMonoidalCategory G₀) :
    BinarySentence G₁ ((b.tensor A').tensor A) b :=
  BinarySentence.comp (.word (.symInv (.rightUnitor b)))
    (((BinarySentence.id b).tensor ev).comp (.word (.sym (.assoc b A' A))))

/-- The cusp beside `z`: born on the right of `z`, died on the right of `z ⊗ A`. -/
def bendCusp (c : BinarySentence G₁ .unit (A.tensor A'))
    (ev : BinarySentence G₁ (A'.tensor A) .unit) (z : FreeMonoidalCategory G₀) :
    BinarySentence G₁ (z.tensor A) (z.tensor A) :=
  BinarySentence.comp (.word (.symInv (.rightUnitor (z.tensor A))))
    (((BinarySentence.id (z.tensor A)).tensor ev).comp
      (BinarySentence.comp (.word (.sym (.assoc (z.tensor A) A' A)))
        ((bendIn c z).tensor (.id A))))

/-- The opposite cusp beside `b`. -/
def bendCusp' (c : BinarySentence G₁ .unit (A.tensor A'))
    (ev : BinarySentence G₁ (A'.tensor A) .unit) (b : FreeMonoidalCategory G₀) :
    BinarySentence G₁ (b.tensor A') (b.tensor A') :=
  ((bendOut ev b).tensor (.id A')).comp (bendIn c (b.tensor A'))

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g)}
  {x a b d a' b' : FreeMonoidalCategory G₀}

namespace PartOperation

/-- An identity tensored to the right commutes with a sentence before the part. -/
theorem conj_after_tensorId (h : BinarySentence G₁ a' a) (d : FreeMonoidalCategory G₀) :
    Conj t ((afterSentence (N := N) (o := o) (m := m) (b := b) h).andThen
        (tensorRight (BinarySentence.id d)))
      ((tensorRight (BinarySentence.id d)).andThen (afterSentence (h.tensor (.id d)))) :=
  ((conj_tensorRight (IsCoherenceIso.symbol (.rightUnitComp (.id d))).symm).precomp
    (afterSentence h)).trans (conj_tensorComp h (.id d) (.id d)).symm

/-- An identity tensored to the right commutes with a sentence after the part. -/
theorem conj_then_tensorId (h : BinarySentence G₁ b b') (d : FreeMonoidalCategory G₀) :
    Conj t ((thenSentence (N := N) (o := o) (m := m) (a := a) h).andThen
        (tensorRight (BinarySentence.id d)))
      ((tensorRight (BinarySentence.id d)).andThen (thenSentence (h.tensor (.id d)))) :=
  ((conj_tensorRight (IsCoherenceIso.symbol (.rightUnitComp (.id d))).symm).precomp
    (thenSentence h)).trans (conj_compTensor h (.id d) (.id d)).symm

/-- A tensor product with a sentence on the right is one with an identity, followed by that
sentence. -/
theorem conj_tensorRight_split' (h : BinarySentence G₁ a' b') :
    Conj t (tensorRight (N := N) (o := o) (m := m) (a := a) (b := b) h)
      ((tensorRight (BinarySentence.id a')).andThen
        (thenSentence ((BinarySentence.id b).tensor h))) :=
  (conj_tensorRight (IsCoherenceIso.symbol (.rightUnitComp h)).symm).trans
    ((conj_idThen.symm.context (.leftOf (h.comp (BinarySentence.id a')) .hole)).trans
      (conj_compTensor (.id b) h (.id a')).symm)

/-- A sentence in the other factor slides past the part. -/
theorem conj_slide (h : BinarySentence G₁ a' b') :
    Conj t
      ((tensorRight (N := N) (o := o) (m := m) (a := a) (b := b) (BinarySentence.id a')).andThen
        (thenSentence ((BinarySentence.id b).tensor h)))
      ((tensorRight (BinarySentence.id b')).andThen
        (afterSentence ((BinarySentence.id a).tensor h))) :=
  (conj_tensorRight_split' h).symm.trans (conj_tensorRight_split h)

/-- A naturality square of a structure symbol may be read backwards. -/
theorem conj_symInv_square {a₁ b₁ a₂ b₂ : FreeMonoidalCategory G₀}
    {F : PartOperation N o m a b a₁ b₁} {G : PartOperation N o m a b a₂ b₂}
    (s : BinaryWord₁.Symbol G₀ a₂ a₁) (s' : BinaryWord₁.Symbol G₀ b₂ b₁)
    (h : Conj t (F.andThen (afterSentence (.word (.sym s))))
      (G.andThen (thenSentence (.word (.sym s'))))) :
    Conj t (G.andThen (afterSentence (.word (.symInv s))))
      (F.andThen (thenSentence (.word (.symInv s')))) :=
  -- insert `s'` followed by its inverse
  (conj_idThen.symm.precomp (G.andThen (afterSentence (.word (.symInv s))))).trans <|
    ((conj_thenSentence (IsCoherenceIso.symbol (.unit s'))).precomp
      (G.andThen (afterSentence (.word (.symInv s))))).trans <|
    ((conj_assocBefore (.word (.symInv s')) (.word (.sym s'))).symm.precomp
      (G.andThen (afterSentence (.word (.symInv s))))).trans <|
    -- pass it to the other side
    (((conj_assocMiddle (.word (.sym s')) (.word (.symInv s))).symm.context
      (.before (.word (.symInv s')) .hole)).precomp G).trans <|
    (h.symm.context (.after (.word (.symInv s)) (.before (.word (.symInv s')) .hole))).trans <|
    -- cancel
    (((conj_assocAfter (.word (.sym s)) (.word (.symInv s))).context
      (.before (.word (.symInv s')) .hole)).precomp F).trans <|
    (((conj_afterSentence (IsCoherenceIso.symbol (.counit s))).context
      (.before (.word (.symInv s')) .hole)).precomp F).trans
      ((conj_idAfter.context (.before (.word (.symInv s')) .hole)).precomp F)

/-- The right unit removes the tensor factor `1`. -/
theorem conj_removeUnit :
    Conj (t := t) (N := N) (o := o) (m := m)
      ((tensorRight (a := a) (b := b) (BinarySentence.id .unit)).andThen
        (thenSentence (.word (.symInv (.rightUnitor b)))))
      (afterSentence (.word (.symInv (.rightUnitor a)))) :=
  (conj_symInv_square (G := PartOperation.refl a b) (.rightUnitor a) (.rightUnitor b)
    conj_rightUnit).symm

/-- Two identities tensored to the right, associated. -/
theorem conj_tensorId_assoc (d d' : FreeMonoidalCategory G₀) :
    Conj (t := t) (N := N) (o := o) (m := m) (a := a) (b := b)
      ((tensorRight (BinarySentence.id (d.tensor d'))).andThen
        (afterSentence (.word (.sym (.assoc a d d')))))
      (((tensorRight (BinarySentence.id d)).andThen (tensorRight (BinarySentence.id d'))).andThen
        (thenSentence (.word (.sym (.assoc b d d'))))) :=
  ((conj_tensorRight (IsCoherenceIso.symbol (.tensorUnit d d'))).context
    (.after (.word (.sym (.assoc a d d'))) .hole)).trans (conj_assocNat (.id d) (.id d'))

variable (c : BinarySentence G₁ .unit (A.tensor A')) (ev : BinarySentence G₁ (A'.tensor A) .unit)

/-- Bending away and back is whiskering by the cusp. -/
theorem conj_bend_bendBack {z : FreeMonoidalCategory G₀} :
    Conj (t := t) (N := N) (o := o) (m := m) (a := z.tensor A) (b := b)
      ((((tensorRight (BinarySentence.id A')).andThen (afterSentence (bendIn c z))).andThen
        (tensorRight (BinarySentence.id A))).andThen (thenSentence (bendOut ev b)))
      (afterSentence (bendCusp c ev z)) := by
  let p : BinarySentence G₁ (b.tensor (A'.tensor A)) (b.tensor .unit) :=
    (BinarySentence.id b).tensor ev
  let pz : BinarySentence G₁ ((z.tensor A).tensor (A'.tensor A)) ((z.tensor A).tensor .unit) :=
    (BinarySentence.id (z.tensor A)).tensor ev
  let α : BinarySentence G₁ (((z.tensor A).tensor A').tensor A)
      ((z.tensor A).tensor (A'.tensor A)) := .word (.sym (.assoc (z.tensor A) A' A))
  let αb : BinarySentence G₁ ((b.tensor A').tensor A) (b.tensor (A'.tensor A)) :=
    .word (.sym (.assoc b A' A))
  let r' : BinarySentence G₁ (b.tensor .unit) b := .word (.symInv (.rightUnitor b))
  let B : BinarySentence G₁ (z.tensor A) (((z.tensor A).tensor A').tensor A) :=
    (bendIn c z).tensor (.id A)
  let T := tensorRight (N := N) (o := o) (m := m) (a := z.tensor A) (b := b)
    (BinarySentence.id A')
  let TT := T.andThen (tensorRight (BinarySentence.id A))
  let T₂ := tensorRight (N := N) (o := o) (m := m) (a := z.tensor A) (b := b)
    (BinarySentence.id (A'.tensor A))
  let T₁ := tensorRight (N := N) (o := o) (m := m) (a := z.tensor A) (b := b)
    (BinarySentence.id .unit)
  have h₁ : Conj t
      ((((T.andThen (afterSentence (bendIn c z))).andThen
        (tensorRight (BinarySentence.id A))).andThen (thenSentence (bendOut ev b))))
      ((TT.andThen (thenSentence (bendOut ev b))).andThen (afterSentence B)) :=
    (((conj_after_tensorId (bendIn c z) A).precomp T).context
      (.before (bendOut ev b) .hole)).trans
      ((conj_assocMiddle (bendOut ev b) B).symm.precomp TT)
  have h₂ : Conj t (TT.andThen (thenSentence (bendOut ev b)))
      (((TT.andThen (thenSentence αb)).andThen (thenSentence p)).andThen (thenSentence r')) :=
    ((conj_assocBefore r' (p.comp αb)).symm.precomp TT).trans
      ((((conj_assocBefore p αb).symm.precomp TT).context (.before r' .hole)))
  have h₃ : Conj t ((TT.andThen (thenSentence αb)).andThen (thenSentence p))
      ((T₁.andThen (afterSentence pz)).andThen (afterSentence α)) :=
    ((conj_tensorId_assoc (a := z.tensor A) (b := b) A' A).symm.context (.before p .hole)).trans
      (((conj_assocMiddle p α).symm.precomp T₂).trans
        ((conj_slide ev).context (.after α .hole)))
  have h₄ : Conj t (((T₁.andThen (afterSentence pz)).andThen (afterSentence α)).andThen
        (thenSentence r'))
      ((afterSentence (.word (.symInv (.rightUnitor (z.tensor A))))).andThen
        ((afterSentence pz).andThen (afterSentence α))) :=
    ((conj_assocMiddle r' α).symm.precomp (T₁.andThen (afterSentence pz))).trans
      ((((conj_assocMiddle r' pz).symm.precomp T₁).context (.after α .hole)).trans
        (conj_removeUnit.context (.after pz (.after α .hole))))
  refine h₁.trans ?_
  refine ((h₂.trans ((h₃.context (.before r' .hole)).trans h₄)).context (.after B .hole)).trans ?_
  -- collect what comes before
  exact (((conj_assocAfter α B).precomp
      ((afterSentence (.word (.symInv (.rightUnitor (z.tensor A))))).andThen
        (afterSentence pz)))).trans
    (((conj_assocAfter pz (α.comp B)).precomp
      (afterSentence (.word (.symInv (.rightUnitor (z.tensor A)))))).trans
      (conj_assocAfter _ (pz.comp (α.comp B))))

/-- Bending back and away is whiskering by the opposite cusp. -/
theorem conj_bendBack_bend {z : FreeMonoidalCategory G₀} :
    Conj (t := t) (N := N) (o := o) (m := m) (a := z) (b := b.tensor A')
      ((((tensorRight (BinarySentence.id A)).andThen (thenSentence (bendOut ev b))).andThen
        (tensorRight (BinarySentence.id A'))).andThen (afterSentence (bendIn c z)))
      (thenSentence (bendCusp' c ev b)) := by
  let H : BinarySentence G₁ (((b.tensor A').tensor A).tensor A') (b.tensor A') :=
    (bendOut ev b).tensor (.id A')
  let C : BinarySentence G₁ (z.tensor .unit) (z.tensor (A.tensor A')) :=
    (BinarySentence.id z).tensor c
  let Cb : BinarySentence G₁ ((b.tensor A').tensor .unit) ((b.tensor A').tensor (A.tensor A')) :=
    (BinarySentence.id (b.tensor A')).tensor c
  let αi : BinarySentence G₁ (z.tensor (A.tensor A')) ((z.tensor A).tensor A') :=
    .word (.symInv (.assoc z A A'))
  let αib : BinarySentence G₁ ((b.tensor A').tensor (A.tensor A'))
      (((b.tensor A').tensor A).tensor A') := .word (.symInv (.assoc (b.tensor A') A A'))
  let r : BinarySentence G₁ z (z.tensor .unit) := .word (.sym (.rightUnitor z))
  let rb : BinarySentence G₁ (b.tensor A') ((b.tensor A').tensor .unit) :=
    .word (.sym (.rightUnitor (b.tensor A')))
  let T := tensorRight (N := N) (o := o) (m := m) (a := z) (b := b.tensor A')
    (BinarySentence.id A)
  let TT := T.andThen (tensorRight (BinarySentence.id A'))
  let T₂ := tensorRight (N := N) (o := o) (m := m) (a := z) (b := b.tensor A')
    (BinarySentence.id (A.tensor A'))
  let T₁ := tensorRight (N := N) (o := o) (m := m) (a := z) (b := b.tensor A')
    (BinarySentence.id .unit)
  have h₁ : Conj t
      (((T.andThen (thenSentence (bendOut ev b))).andThen
        (tensorRight (BinarySentence.id A'))).andThen (afterSentence (bendIn c z)))
      ((((TT.andThen (afterSentence αi)).andThen (afterSentence C)).andThen
        (afterSentence r)).andThen (thenSentence H)) :=
    (((conj_then_tensorId (bendOut ev b) A').precomp T).context
      (.after (bendIn c z) .hole)).trans
      (((conj_assocMiddle H (bendIn c z)).precomp TT).trans
        ((((conj_assocAfter αi (C.comp r)).symm.precomp TT).trans
          ((conj_assocAfter C r).symm.precomp (TT.andThen (afterSentence αi)))).context
          (.before H .hole)))
  have h₂ : Conj t ((TT.andThen (afterSentence αi)).andThen (afterSentence C))
      ((T₁.andThen (thenSentence Cb)).andThen (thenSentence αib)) :=
    ((conj_symInv_square (F := T₂) (G := TT) (.assoc z A A') (.assoc (b.tensor A') A A')
      (conj_tensorId_assoc A A')).context (.after C .hole)).trans
      (((conj_assocMiddle αib C).precomp T₂).trans
        ((conj_slide c).symm.context (.before αib .hole)))
  have h₃ : Conj t (((T₁.andThen (thenSentence Cb)).andThen (thenSentence αib)).andThen
        (afterSentence r))
      ((thenSentence rb).andThen ((thenSentence Cb).andThen (thenSentence αib))) :=
    ((conj_assocMiddle αib r).precomp (T₁.andThen (thenSentence Cb))).trans
      ((((conj_assocMiddle Cb r).precomp T₁).context (.before αib .hole)).trans
        (conj_rightUnit.context (.before Cb (.before αib .hole))))
  refine h₁.trans ?_
  refine (((h₂.context (.after r .hole)).trans h₃).context (.before H .hole)).trans ?_
  -- collect what comes after
  exact (((conj_assocBefore Cb rb).context (.before αib (.before H .hole))).trans
    (((conj_assocBefore αib (Cb.comp rb)).context (.before H .hole)).trans
      (conj_assocBefore H (αib.comp (Cb.comp rb)))))

end PartOperation

end ShortProofs.TuraevViroExtended
