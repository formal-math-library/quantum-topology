/-
Values on the sentences into right-bracketed words extend to all words.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bend
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.WordEquiv

/-!
# Extending values to all words

Let values be given for the sentences out of the unit into the words of a family to which every
word is carried by structure symbols, keeping composition, coherence paragraphs and whiskering by
sentences between these words.  They extend to values on the sentences out of the unit into all
words.

## Main results

* `ShortProofs.TuraevViroExtended.exists_sentenceValues_of_words`: the extension.
-/

universe w v u₁ w' v' u₁' u t₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace ShortProofs.TuraevViroExtended

open PartOperation

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {N : SymMonBicat.{w, v, u₁}} {oN : G₀ → N.carrier}
  {mN : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord oN a ⟶ N.evalWord oN b)}
  {M : SymMonBicat.{w', v', u₁'}} {oM : G₀ → M.carrier}
  {mM : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord oM a ⟶ M.evalWord oM b)}
  {tN : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence oN mN f ⟶ N.evalSentence oN mN g)}
  {tM : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence oM mM f ⟶ M.evalSentence oM mM g)}

/-- **The extension to all words.** -/
theorem exists_sentenceValues_of_words {ι : Type t₀} (R : ι → FreeMonoidalCategory G₀)
    (hR : ∀ y, ∃ i, Nonempty (StructureEquiv y (R i)))
    (v : ∀ i (s s' : BinarySentence G₁ .unit (R i)),
      (N.evalSentence oN mN s ⟶ N.evalSentence oN mN s') →
        (M.evalSentence oM mM s ⟶ M.evalSentence oM mM s'))
    (hcomp : ∀ i (s s' s'' : BinarySentence G₁ .unit (R i))
      (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s')
      (θ : N.evalSentence oN mN s' ⟶ N.evalSentence oN mN s''),
      v i s s'' (η ≫ θ) = v i s s' η ≫ v i s' s'' θ)
    (hcoh : ∀ i {s s' : BinarySentence G₁ .unit (R i)} (p : Paragraph G₂ s s'), p.IsCoherence →
      v i s s' (N.evalParagraph oN mN tN p) = M.evalParagraph oM mM tM p)
    (hwhisker : ∀ {i j} (h : BinarySentence G₁ (R i) (R j))
      (s s' : BinarySentence G₁ .unit (R i))
      (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s'),
      v j (h.comp s) (h.comp s') (η ▷ N.evalSentence oN mN h) =
        v i s s' η ▷ M.evalSentence oM mM h) :
    ∃ τ : SentenceValues tN tM, ∀ i s s' η, τ.value s s' η = v i s s' η := by
  choose i e using hR
  let q (y : FreeMonoidalCategory G₀) := (e y).some.hom G₁
  let q' (y : FreeMonoidalCategory G₀) := (e y).some.inv G₁
  -- whiskering with the equivalence of a word is bijective
  have hb : ∀ y (s s' : BinarySentence G₁ .unit y), Function.Bijective
      fun x : M.evalSentence oM mM s ⟶ M.evalSentence oM mM s' =>
        x ▷ M.evalSentence oM mM (q y) := by
    intro y s s'
    obtain ⟨⟨φ, -⟩, ⟨ψ, -⟩⟩ := (e y).some.exists_isCoherenceIso (G₁ := G₁) (N := M) (o := oM)
      (m := mM) (t := tM)
    have two {a b : FreeMonoidalCategory G₀} (p : BinarySentence G₁ a b)
        (p' : BinarySentence G₁ b a)
        (he : M.evalSentence oM mM (p'.comp p) ≅ M.evalSentence oM mM (BinarySentence.id a))
        (f g : BinarySentence G₁ .unit a) :
        Function.Bijective fun x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g =>
          x ▷ M.evalSentence oM mM p ▷ M.evalSentence oM mM p' :=
      (PartOperation.conj_assocBefore (t := tM) p' p).bijective (bijective_whiskerRight_of_iso he)
    refine ⟨Function.Injective.of_comp (f := fun x => x ▷ M.evalSentence oM mM (q' y))
      (two (q y) (q' y) φ s s').injective, fun x => ?_⟩
    obtain ⟨x', hx'⟩ := (two (q y) (q' y) φ s s').surjective (x ▷ M.evalSentence oM mM (q' y))
    exact ⟨x', Function.Injective.of_comp (f := fun x => x ▷ M.evalSentence oM mM (q y))
      (g := fun x => x ▷ M.evalSentence oM mM (q' y))
      (two (q' y) (q y) ψ ((q y).comp s) ((q y).comp s')).injective hx'⟩
  choose value hvalue using fun y (s s' : BinarySentence G₁ .unit y)
    (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s') =>
      (hb y s s').surjective (v (i y) ((q y).comp s) ((q y).comp s') (η ▷ N.evalSentence oN mN (q y)))
  replace hvalue : ∀ y (s s' : BinarySentence G₁ .unit y)
      (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s'),
      value y s s' η ▷ M.evalSentence oM mM (q y) =
        v (i y) ((q y).comp s) ((q y).comp s') (η ▷ N.evalSentence oN mN (q y)) := hvalue
  -- values in one context are values in a conjugate one
  have key {j} {a : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ .unit a}
      {K K' : Context G₁ .unit (R j) .unit a}
      {η : N.evalSentence oN mN f ⟶ N.evalSentence oN mN g}
      {x : M.evalSentence oM mM f ⟶ M.evalSentence oM mM g}
      (h : PartOperation.Conj (N := (freeOf (WithGenerator G₂ f g)).freeQuotient)
        (o := (freeOf (WithGenerator G₂ f g)).freeModel.obj)
        (m := fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom e)
        (fun e => (freeOf (WithGenerator G₂ f g)).freeModel.hom₂ e) K.op K'.op)
      (hK : v j _ _ (K'.map N oN mN η) = K'.map M oM mM x) :
      v j _ _ (K.map N oN mN η) = K.map M oM mM x := by
    obtain ⟨p, p', hp, hp', h'⟩ := exists_paragraphs_of_conj h
    rw [map_eq_of_isConjugation hp hp' h' N oN mN tN η, hcomp, hcomp, hK,
      hcoh _ _ (isCoherence_coherencePart p hp), hcoh _ _ (isCoherence_coherencePart p' hp'),
      ← map_eq_of_isConjugation hp hp' h' M oM mM tM x]
  -- the values are those after every sentence into a word of the family
  have hall : ∀ {y j} (h : BinarySentence G₁ y (R j)) (s s' : BinarySentence G₁ .unit y)
      (η : N.evalSentence oN mN s ⟶ N.evalSentence oN mN s'),
      v j (h.comp s) (h.comp s') (η ▷ N.evalSentence oN mN h) =
        value y s s' η ▷ M.evalSentence oM mM h := by
    intro y j h s s' η
    refine key (K := .before h .hole) (K' := .before (q y) (.before (h.comp (q' y)) .hole)) ?_
      ((hwhisker (h.comp (q' y)) _ _ _).trans
        (congrArg (· ▷ M.evalSentence oM mM (h.comp (q' y))) (hvalue y s s' η).symm))
    obtain ⟨φ, hφ⟩ := ((e y).some.exists_isCoherenceIso (G₁ := G₁)
      (N := (freeOf (WithGenerator G₂ s s')).freeQuotient)
      (o := (freeOf (WithGenerator G₂ s s')).freeModel.obj)
      (m := fun e => (freeOf (WithGenerator G₂ s s')).freeModel.hom e)
      (t := fun e => (freeOf (WithGenerator G₂ s s')).freeModel.hom₂ e)).1
    obtain ⟨ψ, hψ⟩ := StructureEquiv.exists_isCoherenceIso_context
      (.before h .hole) ⟨φ, hφ⟩
    exact ((conj_thenSentence (IsCoherenceIso.symbol (.rightUnitComp h)).symm).trans
      ((conj_thenSentence hψ.symm).trans
        ((conj_thenSentence (IsCoherenceIso.symbol (.assocComp h (q' y) (q y))).symm).trans
          (conj_assocBefore (h.comp (q' y)) (q y)).symm)))
  refine ⟨⟨fun {y} => value y, fun {y} s s' s'' η θ => (hb y s s'').injective ?_,
    fun {y s s'} p hp => (hb y s s').injective ?_,
    fun {y z} h s s' η => (hb z _ _).injective ?_⟩, fun j s s' η => ?_⟩
  · change value y s s'' (η ≫ θ) ▷ _ = (value y s s' η ≫ value y s' s'' θ) ▷ _
    refine (hvalue y s s'' _).trans ?_
    rw [comp_whiskerRight, comp_whiskerRight, hvalue, hvalue]
    exact hcomp (i y) ((q y).comp s) ((q y).comp s') ((q y).comp s'')
      (η ▷ N.evalSentence oN mN (q y)) (θ ▷ N.evalSentence oN mN (q y))
  · change value y s s' (N.evalParagraph oN mN tN p) ▷ _ = M.evalParagraph oM mM tM p ▷ _
    refine (hvalue y s s' _).trans ?_
    have e₁ := (Context.before (q y) .hole).evalParagraph_paragraph N oN mN tN p
    have e₂ := (Context.before (q y) .hole).evalParagraph_paragraph M oM mM tM p
    simp only [Context.map] at e₁ e₂
    exact ((congrArg (v _ _ _) e₁.symm).trans
      (hcoh _ _ (Context.isCoherence_paragraph _ p hp))).trans e₂
  · change value z (h.comp s) (h.comp s') (η ▷ _) ▷ _ = (value y s s' η ▷ _) ▷ _
    refine (hvalue z _ _ _).trans ?_
    exact key (K := .before h (.before (q z) .hole)) (K' := .before ((q z).comp h) .hole)
      (conj_assocBefore (q z) h) (hall ((q z).comp h) s s' η)
  · change value _ s s' η = _
    have hinj : Function.Injective fun x : M.evalSentence oM mM s ⟶ M.evalSentence oM mM s' =>
        x ▷ M.evalSentence oM mM (BinarySentence.id (R j)) :=
      (bijective_whiskerRight_of_iso (Iso.refl _)).injective
    exact hinj ((hall (BinarySentence.id (R j)) s s' η).symm.trans (hwhisker _ s s' η))

end ShortProofs.TuraevViroExtended
