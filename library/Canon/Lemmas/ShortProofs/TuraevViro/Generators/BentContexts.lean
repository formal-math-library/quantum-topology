/-
Contexts out of the unit in which the sources of the associator, the braiding and the twist are
bent away.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.ModularBend

/-!
# The bent contexts of one, two and three circles

A part out of one, two or three circles becomes a sentence out of the unit when the circles are
bent to the target one after another.  In every model of the modular presentation these contexts
are injective on 2-cells, so an equality of values in them determines the part.

## Main definitions

* `ShortProofs.TuraevViroExtended.bentOne`, `bentTwo`, `bentThree`: the contexts.

## Main results

* `ShortProofs.TuraevViroExtended.injective_map_bentOne`, `injective_map_bentTwo`,
  `injective_map_bentThree`: they are injective.
-/

universe w v u₁ u

open CategoryTheory Bicategory RibbonGen₁ BordismPresentation.Generation

namespace ShortProofs.TuraevViroExtended

/-- One circle bent to the target. -/
def bentOne (b : FreeMonoidalCategory PUnit.{u + 1}) :
    Context RibbonGen₁.{u} .unit (b.tensor A) A b :=
  .after (.word (.sym (.leftUnitor A)))
    (.leftOf (BinarySentence.id A) (.after (bendIn (Δ.comp RibbonGen₁.u) .unit) .hole))

/-- Two circles bent to the target. -/
def bentTwo (b : FreeMonoidalCategory PUnit.{u + 1}) :
    Context RibbonGen₁.{u} .unit ((b.tensor A).tensor A) (A.tensor A) b :=
  .leftOf (BinarySentence.id A) (.after (bendIn (Δ.comp RibbonGen₁.u) A) (bentOne (b.tensor A)))

/-- Three circles bent to the target. -/
def bentThree (b : FreeMonoidalCategory PUnit.{u + 1}) :
    Context RibbonGen₁.{u} .unit (((b.tensor A).tensor A).tensor A) ((A.tensor A).tensor A) b :=
  .leftOf (BinarySentence.id A)
    (.after (bendIn (Δ.comp RibbonGen₁.u) (A.tensor A)) (bentTwo (b.tensor A)))

variable {N : SymMonBicat.{w, v, u₁}} (ψ : ModularModel.modularRelations.{u}.Model N)
  {z b y : FreeMonoidalCategory PUnit.{u + 1}}

/-- Bending keeps a context injective on 2-cells. -/
theorem injective_map_bend {K : Context RibbonGen₁.{u} .unit y z (b.tensor A)}
    (hK : ∀ f g, Function.Injective (K.map N ψ.obj ψ.hom (f := f) (g := g)))
    (f g : BinarySentence RibbonGen₁.{u} (z.tensor A) b) :
    Function.Injective
      ((Context.leftOf (BinarySentence.id A) (.after (bendIn (Δ.comp RibbonGen₁.u) z) K)).map N
        ψ.obj ψ.hom (f := f) (g := g)) := by
  obtain ⟨i, -⟩ := paragraphIsomorphic_bendCusp ψ z
  have h : Function.Bijective
      ((((Context.leftOf (BinarySentence.id A)
        (.after (bendIn (Δ.comp RibbonGen₁.u) z) .hole) :
          Context RibbonGen₁.{u} z (b.tensor A) (z.tensor A) b).op (N := N) (o := ψ.obj)
          (m := fun e => ψ.hom e)).andThen
        (Context.leftOf (BinarySentence.id A)
          (.before (bendOut (RibbonGen₁.e.comp RibbonGen₁.m) b) .hole) :
            Context RibbonGen₁.{u} (z.tensor A) b z (b.tensor A)).op).map (f := f) (g := g)) :=
    (PartOperation.conj_bend_bendBack (t := fun e => ψ.hom₂ e) (Δ.comp RibbonGen₁.u)
      (RibbonGen₁.e.comp RibbonGen₁.m)).bijective (bijective_whiskerLeft_of_iso i)
  intro x x' e
  exact h.injective (congrArg (Context.map N ψ.obj ψ.hom
    (Context.leftOf (BinarySentence.id A)
      (.before (bendOut (RibbonGen₁.e.comp RibbonGen₁.m) b) .hole) :
        Context RibbonGen₁.{u} (z.tensor A) b z (b.tensor A))) (hK _ _ e))

/-- One bent circle is an injective context. -/
theorem injective_map_bentOne (f g : BinarySentence RibbonGen₁.{u} A b) :
    Function.Injective ((bentOne b).map N ψ.obj ψ.hom (f := f) (g := g)) := by
  have h : Function.Bijective
      (((PartOperation.afterSentence (N := N) (o := ψ.obj) (m := fun e => ψ.hom e) (b := b)
        (.word (.sym (.leftUnitor A)))).andThen
        (PartOperation.afterSentence (.word (.symInv (.leftUnitor A))))).map (f := f) (g := g)) :=
    (PartOperation.conj_assocAfter (t := fun e => ψ.hom₂ e) _ _).bijective
      (bijective_whiskerLeft_of_iso
        (N.evalSymbol₂ ψ.obj ψ.hom (.counit (.leftUnitor A))))
  intro x x' e
  exact h.injective (congrArg
    ((PartOperation.afterSentence (N := N) (o := ψ.obj) (m := fun e => ψ.hom e) (b := b)
      (.word (.symInv (.leftUnitor A)))).map)
    (injective_map_bend ψ (K := .hole)
      (fun _ _ _ _ e => by simp only [Context.map] at e; exact e) _ _ e))

/-- Two bent circles are an injective context. -/
theorem injective_map_bentTwo (f g : BinarySentence RibbonGen₁.{u} (A.tensor A) b) :
    Function.Injective ((bentTwo b).map N ψ.obj ψ.hom (f := f) (g := g)) :=
  injective_map_bend ψ (fun f g => injective_map_bentOne ψ f g) f g

/-- Three bent circles are an injective context. -/
theorem injective_map_bentThree (f g : BinarySentence RibbonGen₁.{u} ((A.tensor A).tensor A) b) :
    Function.Injective ((bentThree b).map N ψ.obj ψ.hom (f := f) (g := g)) :=
  injective_map_bend ψ (fun f g => injective_map_bentTwo ψ f g) f g

end ShortProofs.TuraevViroExtended
