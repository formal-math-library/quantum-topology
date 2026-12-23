/-
The associator, the braiding and the twist as the generating 2-cells of a computad.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.ContextTransfer

/-!
# The generators given by mapping cylinders

Of the generating 2-cells of the anomaly-free modular presentation the associator, the braiding
and the twist are mapping cylinders of diffeomorphisms.  Systems of pieces are built over these
three alone, and a paragraph with one of them in a context has the value that it has among all
generators.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsCylinderCell`, `CylinderCell`: the three generators.

## Main results

* `ShortProofs.TuraevViroExtended.evalParagraph_cylinderCell`: the comparison of values.
-/

universe w v u₁ u

open CategoryTheory Bicategory RibbonGen₁

namespace ShortProofs.TuraevViroExtended

/-- The generator is the associator, the braiding or the twist. -/
inductive IsCylinderCell : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b}, RibbonGen₂.{u} f g → Prop
  /-- The associator. -/
  | alpha : IsCylinderCell RibbonGen₂.alpha
  /-- The braiding. -/
  | beta : IsCylinderCell RibbonGen₂.beta
  /-- The twist. -/
  | theta : IsCylinderCell RibbonGen₂.theta

/-- The generating 2-cells of the computad with these three alone. -/
abbrev CylinderCell {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f g : BinarySentence RibbonGen₁.{u} a b) : Type u :=
  {x : RibbonGen₂.{u} f g // IsCylinderCell x}

variable (N : SymMonBicat.{w, v, u₁}) (o : PUnit.{u + 1} → N.carrier)
  (m : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}, RibbonGen₁.{u} a b →
    (N.evalWord o a ⟶ N.evalWord o b))
  (t : ∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b},
    RibbonGen₂.{u} f g → (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- In a context one of the three cells has the value that it has among all generators. -/
theorem evalParagraph_cylinderCell {x y a b : FreeMonoidalCategory PUnit.{u + 1}}
    (K : Context RibbonGen₁.{u} x y a b) {f g : BinarySentence RibbonGen₁.{u} a b}
    (c : CylinderCell f g) :
    N.evalParagraph o m (fun e : CylinderCell _ _ => t e.1)
        (K.paragraph (Paragraph.ofGen (G₂ := CylinderCell.{u}) c)) =
      N.evalParagraph o m t (K.paragraph (Paragraph.ofGen c.1)) :=
  (K.evalParagraph_paragraph N o m _ _).trans
    ((K.evalParagraph_paragraph N o m t (Paragraph.ofGen c.1)).symm)

end ShortProofs.TuraevViroExtended
