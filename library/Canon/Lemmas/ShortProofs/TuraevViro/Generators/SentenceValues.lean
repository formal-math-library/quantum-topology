/-
Second values of the 2-cells between sentences out of the unit, and the parts that agree with them.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.ContextTransfer

/-!
# Values on the sentences out of the unit

Let two models of the generators of a computad be given, in `N` and in `M`.  Values on sentences
out of the unit send a 2-cell of `N` between values of such sentences to one of `M` between
theirs; they keep vertical composition, take coherence paragraphs to coherence paragraphs and
commute with whiskering by sentences applied afterwards.  State sums are such values.  A 2-cell
`x` of `M` agrees with a 2-cell `η` of `N` between sentences with any source when the values take
`η` in every context to `x` in that context.  It is enough to test the contexts in which the part
is tensored with an identity and follows one sentence, and there the sentence may be replaced by
an isomorphic one.

## Main definitions

* `ShortProofs.TuraevViroExtended.SentenceValues`: the values.
* `ShortProofs.TuraevViroExtended.SentenceValues.Agree`: the agreement.
* `ShortProofs.TuraevViroExtended.Context.part`: the contexts that suffice.

## Main results

* `SentenceValues.agree_of_part`, `SentenceValues.value_part_of_iso`: the two reductions.
* `SentenceValues.agree_paragraph`: agreement passes from the generators to all paragraphs.
-/

universe w v u₁ w' v' u₁' u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {x a b c : FreeMonoidalCategory G₀}

/-- The context in which the part is tensored with the identity of the word `c` and follows
`l`. -/
def Context.part (c : FreeMonoidalCategory G₀) (l : BinarySentence G₁ x (a.tensor c)) :
    Context G₁ x (b.tensor c) a b :=
  .leftOf (BinarySentence.id c) (.after l .hole)

variable {N : SymMonBicat.{w, v, u₁}} {oN : G₀ → N.carrier}
  {mN : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord oN a ⟶ N.evalWord oN b)}
  {M : SymMonBicat.{w', v', u₁'}} {oM : G₀ → M.carrier}
  {mM : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord oM a ⟶ M.evalWord oM b)}

/-- Values in `M` of the 2-cells of `N` between sentences out of the unit. -/
structure SentenceValues
    (tN : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence oN mN f ⟶ N.evalSentence oN mN g))
    (tM : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)) where
  /-- The value. -/
  value : ∀ {y : FreeMonoidalCategory G₀} (s s' : BinarySentence G₁ .unit y),
    (N.evalSentence oN mN s ⟶ N.evalSentence oN mN s') →
      (M.evalSentence oM mM s ⟶ M.evalSentence oM mM s')
  /-- Vertical composition is kept. -/
  value_comp : ∀ {y : FreeMonoidalCategory G₀} (s s' s'' : BinarySentence G₁ .unit y)
    (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s')
    (θ : N.evalSentence oN mN s' ⟶ N.evalSentence oN mN s''),
    value s s'' (η ≫ θ) = value s s' η ≫ value s' s'' θ
  /-- Coherence paragraphs keep their values. -/
  value_coherence : ∀ {y : FreeMonoidalCategory G₀} {s s' : BinarySentence G₁ .unit y}
    (p : Paragraph G₂ s s'), p.IsCoherence →
      value s s' (N.evalParagraph oN mN tN p) = M.evalParagraph oM mM tM p
  /-- Whiskering by a sentence applied afterwards is kept. -/
  value_whiskerRight : ∀ {y z : FreeMonoidalCategory G₀} (h : BinarySentence G₁ y z)
    (s s' : BinarySentence G₁ .unit y)
    (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s'),
    value (h.comp s) (h.comp s') (η ▷ N.evalSentence oN mN h) =
      value s s' η ▷ M.evalSentence oM mM h

variable {tN : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence oN mN f ⟶ N.evalSentence oN mN g)}
  {tM : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)}

namespace SentenceValues

variable (τ : SentenceValues tN tM)

/-- The 2-cells `η` and `x` agree: the values take `η` in every context to `x` in it. -/
def Agree {f g : BinarySentence G₁ a b} (η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g)
    (x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g) : Prop :=
  ∀ (y : FreeMonoidalCategory G₀) (K : Context G₁ .unit y a b),
    τ.value _ _ (K.map N oN mN η) = K.map M oM mM x

/-- The value of an identity is the identity. -/
theorem value_id {y : FreeMonoidalCategory G₀} (s : BinarySentence G₁ .unit y) :
    τ.value s s (𝟙 _) = 𝟙 _ := by
  have h := τ.value_coherence (Paragraph.idCell s) trivial
  simpa [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With] using h

/-- The value of an isomorphism is one. -/
theorem isIso_value {y : FreeMonoidalCategory G₀} {s s' : BinarySentence G₁ .unit y}
    (i : N.evalSentence oN mN s ≅ N.evalSentence oN mN s') : IsIso (τ.value s s' i.hom) :=
  ⟨τ.value s' s i.inv, by rw [← τ.value_comp, i.hom_inv_id, τ.value_id],
    by rw [← τ.value_comp, i.inv_hom_id, τ.value_id]⟩

/-- Values in a context are values in a conjugate one. -/
theorem value_map_of_isConjugation {f g : BinarySentence G₁ a b} {y : FreeMonoidalCategory G₀}
    {K K' : Context G₁ .unit y a b}
    {p : Paragraph (WithGenerator G₂ f g) (K.plug f) (K'.plug f)}
    {q : Paragraph (WithGenerator G₂ f g) (K'.plug g) (K.plug g)}
    (hp : p.IsCoherence) (hq : q.IsCoherence) (h : IsConjugation K K' p q)
    {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
    (hK : τ.value _ _ (K'.map N oN mN η) = K'.map M oM mM x) :
    τ.value _ _ (K.map N oN mN η) = K.map M oM mM x := by
  rw [map_eq_of_isConjugation hp hq h N oN mN tN η, τ.value_comp, τ.value_comp, hK,
    τ.value_coherence _ (isCoherence_coherencePart p hp),
    τ.value_coherence _ (isCoherence_coherencePart q hq),
    ← map_eq_of_isConjugation hp hq h M oM mM tM x]

/-- It is enough to test the contexts in which the part is tensored with an identity and follows
one sentence. -/
theorem agree_of_part {f g : BinarySentence G₁ a b}
    {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
    (h : ∀ (c : FreeMonoidalCategory G₀) (l : BinarySentence G₁ .unit (a.tensor c)),
      τ.value _ _ ((Context.part c l).map N oN mN η) = (Context.part c l).map M oM mM x) :
    τ.Agree η x := fun y K => by
  obtain ⟨c, l, r, p, q, hp, hq, hK⟩ := K.exists_conjugation_normal (G₂ := G₂) f g
  refine τ.value_map_of_isConjugation hp hq hK ?_
  exact (τ.value_whiskerRight r ((Context.part c l).plug f) ((Context.part c l).plug g)
    ((Context.part c l).map N oN mN η)).trans (congrArg (· ▷ M.evalSentence oM mM r) (h c l))

/-- The sentence which a part follows may be replaced by an isomorphic one. -/
theorem value_part_of_iso {f g : BinarySentence G₁ a b}
    {l l' : BinarySentence G₁ .unit (a.tensor c)}
    (z : N.evalSentence oN mN l ≅ N.evalSentence oN mN l')
    {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
    {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
    (h : τ.value _ _ ((Context.part c l').map N oN mN η) = (Context.part c l').map M oM mM x) :
    τ.value _ _ ((Context.part c l).map N oN mN η) = (Context.part c l).map M oM mM x := by
  let F := f.tensor (BinarySentence.id c)
  let G := g.tensor (BinarySentence.id c)
  have := τ.isIso_value z
  let T : N.evalSentence oN mN F ⟶ N.evalSentence oN mN G :=
    tensorMap₂ N.monoidal.tensor η (𝟙 _)
  let U : M.evalSentence oM mM F ⟶ M.evalSentence oM mM G :=
    tensorMap₂ M.monoidal.tensor x (𝟙 _)
  change τ.value (F.comp l) (G.comp l) (N.evalSentence oN mN l ◁ T) =
    M.evalSentence oM mM l ◁ U
  change τ.value (F.comp l') (G.comp l') (N.evalSentence oN mN l' ◁ T) =
    M.evalSentence oM mM l' ◁ U at h
  have e : τ.value (F.comp l) (G.comp l) (N.evalSentence oN mN l ◁ T) ≫
      τ.value l l' z.hom ▷ M.evalSentence oM mM G =
        τ.value l l' z.hom ▷ M.evalSentence oM mM F ≫ M.evalSentence oM mM l' ◁ U :=
    (congrArg (_ ≫ ·) (τ.value_whiskerRight G l l' z.hom).symm).trans
      ((τ.value_comp (F.comp l) (G.comp l) (G.comp l') _ _).symm.trans
        ((congrArg (τ.value (F.comp l) (G.comp l')) (whisker_exchange z.hom T)).trans
          ((τ.value_comp (F.comp l) (F.comp l') (G.comp l') _ _).trans
            (congrArg₂ (· ≫ ·) (τ.value_whiskerRight F l l' z.hom) h))))
  exact (cancel_mono
    (whiskerRightIso (asIso (τ.value l l' z.hom)) (M.evalSentence oM mM G)).hom).1
      (e.trans (whisker_exchange _ _).symm)

/-- Values of coherence paragraphs agree. -/
theorem agree_coherence {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g)
    (hp : p.IsCoherence)
    (t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)) :
    τ.Agree (N.evalParagraph oN mN tN p) (M.evalParagraph oM mM t' p) := fun y K => by
  rw [← K.evalParagraph_paragraph N oN mN tN p,
    τ.value_coherence _ (K.isCoherence_paragraph p hp),
    evalParagraph_eq_of_isCoherence tM t' _ (K.isCoherence_paragraph p hp),
    K.evalParagraph_paragraph M oM mM t' p]

variable {t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)}
  (hgen : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    τ.Agree (tN e) (t' e))

include hgen

set_option linter.unusedSectionVars false in
mutual

/-- Agreement passes from the generators to all paragraphs. -/
theorem agree_paragraph : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g), τ.Agree (N.evalParagraph oN mN tN p) (M.evalParagraph oM mM t' p)
  | _, _, _, _, .single e => agree_atom e
  | _, _, _, _, .cons e p => fun y K => by
    simp only [SymMonBicat.evalParagraphOf]
    rw [K.map_comp, K.map_comp, τ.value_comp, agree_paragraph p y K, agree_atom e y K]

/-- The same for a paragraph that is not a concatenation. -/
theorem agree_atom : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (e : Paragraph.Atom G₂ f g),
      τ.Agree (N.evalAtomWith oN (fun _ => 𝟙 _) (fun _ => Iso.refl _) mN tN e)
        (M.evalAtomWith oM (fun _ => 𝟙 _) (fun _ => Iso.refl _) mM t' e)
  | _, _, _, _, .word (.gen e) => hgen e
  | _, _, _, _, .word (.sym z) => τ.agree_coherence (Paragraph.ofSym z) trivial t'
  | _, _, _, _, .word (.symInv z) => τ.agree_coherence (Paragraph.ofSymInv z) trivial t'
  | _, _, _, _, .hcomp (f := f) (g := g) (f' := f') (g' := g') p p' => fun y K => by
    refine ((congrArg (τ.value _ _) (K.map_comp N oN mN (f := f.comp f') (g := f.comp g')
      (h := g.comp g') _ _)).trans (τ.value_comp _ _ _ _ _)).trans (.trans ?_
        (K.map_comp M oM mM (f := f.comp f') (g := f.comp g') (h := g.comp g') _ _).symm)
    exact congrArg₂ (· ≫ ·) (agree_paragraph p' y (.before f K))
      (agree_paragraph p y (.after g' K))
  | _, _, _, _, .tensor (f := f) (g := g) (f' := f') (g' := g') p p' => fun y K => by
    have hN : tensorMap₂ N.monoidal.tensor (N.evalParagraph oN mN tN p)
        (N.evalParagraph oN mN tN p') =
        tensorMap₂ N.monoidal.tensor (N.evalParagraph oN mN tN p) (𝟙 _) ≫
          tensorMap₂ N.monoidal.tensor (𝟙 _) (N.evalParagraph oN mN tN p') :=
      (congrArg₂ (tensorMap₂ N.monoidal.tensor) (Category.comp_id _).symm
        (Category.id_comp _).symm).trans (tensorMap₂_comp _ _ _ _ _)
    have hM : tensorMap₂ M.monoidal.tensor (M.evalParagraph oM mM t' p)
        (M.evalParagraph oM mM t' p') =
        tensorMap₂ M.monoidal.tensor (M.evalParagraph oM mM t' p) (𝟙 _) ≫
          tensorMap₂ M.monoidal.tensor (𝟙 _) (M.evalParagraph oM mM t' p') :=
      (congrArg₂ (tensorMap₂ M.monoidal.tensor) (Category.comp_id _).symm
        (Category.id_comp _).symm).trans (tensorMap₂_comp _ _ _ _ _)
    refine (((congrArg (τ.value _ _) ((congrArg (K.map N oN mN) hN).trans
      (K.map_comp N oN mN (f := f.tensor f') (g := g.tensor f') (h := g.tensor g') _ _))).trans
        (τ.value_comp _ _ _ _ _))).trans (.trans ?_ ((congrArg (K.map M oM mM) hM).trans
      (K.map_comp M oM mM (f := f.tensor f') (g := g.tensor f') (h := g.tensor g') _ _)).symm)
    exact congrArg₂ (· ≫ ·) (agree_paragraph p y (.leftOf f' K))
      (agree_paragraph p' y (.rightOf g K))

end

end SentenceValues

end ShortProofs.TuraevViroExtended
