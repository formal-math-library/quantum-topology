/-
Injective contexts out of the unit into right-bracketed words.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.BentContexts
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.HomomorphismValues
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.WordEquiv

/-!
# Bent contexts into right-bracketed words

A context carried along an equivalence of words made of structure symbols stays injective on
2-cells in every model.  So parts out of one, two and three circles have contexts out of the unit
into words `circlesWord n` that are injective in every modular model.

## Main definitions

* `ShortProofs.TuraevViroExtended.Context.into`: a context followed by a sentence.

## Main results

* `ShortProofs.TuraevViroExtended.exists_injective_context_circlesWord`: the contexts.
-/

universe w v u₁ u

open CategoryTheory Bicategory RibbonGen₁ BordismPresentation.Surfaces

namespace ShortProofs.TuraevViroExtended

section Into

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {x y y' : FreeMonoidalCategory G₀}

/-- A context followed by the sentence `q`. -/
def Context.into (q : BinarySentence G₁ y y') : ∀ {a b : FreeMonoidalCategory G₀},
    Context G₁ x y a b → Context G₁ x y' a b
  | _, _, .hole => .before q .hole
  | _, _, .after h K => .after h (K.into q)
  | _, _, .before h K => .before h (K.into q)
  | _, _, .rightOf h K => .rightOf h (K.into q)
  | _, _, .leftOf h K => .leftOf h (K.into q)

variable {N : SymMonBicat.{w, v, u₁}} {o : G₀ → N.carrier}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}

/-- Equal values in a context followed by `q` are equal values in the context, followed by
`q`. -/
theorem Context.whiskerRight_map_eq (q : BinarySentence G₁ y y') :
    ∀ {a b : FreeMonoidalCategory G₀} (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
      (η η' : N.evalSentence o m f ⟶ N.evalSentence o m g),
      (K.into q).map N o m η = (K.into q).map N o m η' →
        K.map N o m η ▷ N.evalSentence o m q = K.map N o m η' ▷ N.evalSentence o m q
  | _, _, .hole, _, _, _, _, e => e
  | _, _, .after _ K, _, _, _, _, e => Context.whiskerRight_map_eq q K _ _ e
  | _, _, .before _ K, _, _, _, _, e => Context.whiskerRight_map_eq q K _ _ e
  | _, _, .rightOf _ K, _, _, _, _, e => Context.whiskerRight_map_eq q K _ _ e
  | _, _, .leftOf _ K, _, _, _, _, e => Context.whiskerRight_map_eq q K _ _ e

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

include t

/-- A context followed by a structure equivalence stays injective on 2-cells. -/
theorem Context.injective_map_into (p : StructureEquiv y y') {a b : FreeMonoidalCategory G₀}
    (K : Context G₁ x y a b) {f g : BinarySentence G₁ a b}
    (hK : Function.Injective (K.map N o m (f := f) (g := g))) :
    Function.Injective ((K.into (p.hom G₁)).map N o m (f := f) (g := g)) := by
  obtain ⟨⟨φ, -⟩, ⟨ψ, -⟩⟩ := p.exists_isCoherenceIso (G₁ := G₁) (N := N) (o := o) (m := m) (t := t)
  intro η η' e
  exact hK ((bijective_whiskerRight_of_isEquivalence
    (i := N.evalSentence o m (p.hom G₁)) ⟨N.evalSentence o m (p.inv G₁), ⟨φ.symm⟩, ⟨ψ⟩⟩ _
      _).injective
      (Context.whiskerRight_map_eq _ K η η' e))

end Into

/-- **Parts out of one, two or three circles have injective contexts into right-bracketed
words.** -/
theorem exists_injective_context_circlesWord {a : FreeMonoidalCategory PUnit.{1}}
    (ha : a = A ∨ a = A.tensor A ∨ a = (A.tensor A).tensor A)
    (b : FreeMonoidalCategory PUnit.{1}) :
    ∃ (n : ℕ) (K : Context RibbonGen₁.{0} .unit (circlesWord n) a b),
      ∀ (N : SymMonBicat.{w, v, u₁}) (ψ : ModularModel.modularRelations.{0}.Model N)
        (f g : BinarySentence RibbonGen₁.{0} a b),
        Function.Injective (K.map N ψ.obj ψ.hom (f := f) (g := g)) := by
  have key : ∀ (y : FreeMonoidalCategory PUnit.{1}) (K : Context RibbonGen₁.{0} .unit y a b),
      (∀ (N : SymMonBicat.{w, v, u₁}) (ψ : ModularModel.modularRelations.{0}.Model N)
        (f g : BinarySentence RibbonGen₁.{0} a b),
        Function.Injective (K.map N ψ.obj ψ.hom (f := f) (g := g))) →
      ∃ (n : ℕ) (K : Context RibbonGen₁.{0} .unit (circlesWord n) a b),
        ∀ (N : SymMonBicat.{w, v, u₁}) (ψ : ModularModel.modularRelations.{0}.Model N)
          (f g : BinarySentence RibbonGen₁.{0} a b),
          Function.Injective (K.map N ψ.obj ψ.hom (f := f) (g := g)) := by
    intro y K hK
    obtain ⟨n, ⟨p⟩⟩ := exists_structureEquiv_circlesWord y
    exact ⟨n, K.into (p.hom _), fun N ψ f g =>
      Context.injective_map_into (fun e => ψ.hom₂ e) p K (hK N ψ f g)⟩
  rcases ha with rfl | rfl | rfl
  · exact key _ (bentOne b) fun N ψ => injective_map_bentOne ψ
  · exact key _ (bentTwo b) fun N ψ => injective_map_bentTwo ψ
  · exact key _ (bentThree b) fun N ψ => injective_map_bentThree ψ

end ShortProofs.TuraevViroExtended
