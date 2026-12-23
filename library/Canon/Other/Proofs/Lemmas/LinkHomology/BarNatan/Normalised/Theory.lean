import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Value
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Value

/-!
# The normalised theory of columns

With a colour cycle of the formal complex of each drawn diagram, a column has as morphisms the
normalised classes of the maps by generators over its disc, and a change of drawing the normalised
classes of the formal maps of its relabelling. A morphism is normalised where it is the normalised
class of a map whose class up to sign is the given one.

## Main definitions

* `LinkCobordism.normalisedTheory`: the theory;
* `LinkCobordism.IsNormalisedStep`: the normalised classes of the maps of steps;
* `LinkCobordism.IsNormalisedOf`: the relation of their morphisms.
-/

noncomputable section

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

/-- The formal bracket of a drawn diagram over the integers. -/
abbrev drawnBracket (X : DrawnDiagram) : CochainComplex (Mat_ (UndottedCob ℤ 0)) ℤ :=
  (VirtualTangleDiagram.ofLinkDiagram X.diagram).bracket ℤ X.drawing.isPlanar_ofLinkDiagram

/-- A colour cycle for each drawn diagram. -/
abbrev DrawnColouring : Type :=
  ∀ X : DrawnDiagram, ColourCycle (drawnBracket X) Fin.elim0

variable (col : DrawnColouring)

/-- The theory of normalised classes over the Gaussian integers. -/
abbrev normalisedTheory :
    ColumnTheory (HomotopyCategory (Mat_ (UndottedCob GaussianInt 0)) (ComplexShape.up ℤ)) where
  obj X := gaussianBracket (VirtualTangleDiagram.ofLinkDiagram X.diagram)
    X.drawing.isPlanar_ofLinkDiagram
  IsColumnMap {_ _ _ _ _ _ _ X Y} K d φ := ∃ g, IsDegreeGenerator (d + K.signShift) g ∧
    φ = normalised (col X) (col Y) (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))
  IsRelabelMap {X Y} M φ := ∃ ψ, (MovieStep.relabel M).IsFormalStepMap ℤ
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram ψ ∧
      φ = normalised (col X) (col Y) ψ

/-- The normalised classes of the formal maps of a step. -/
def IsNormalisedStep (X Y : DrawnDiagram) (step : MovieStep X.diagram Y.diagram)
    (n : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y) : Prop :=
  ∃ ψ, step.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram ψ ∧
    n = normalised (col X) (col Y) ψ

/-- `φ'` is the normalised class of a map with the property `P` whose class up to sign is `φ`. -/
def IsNormalisedOf
    (P : ∀ X Y : DrawnDiagram, (drawnBracket X ⟶ drawnBracket Y) → Prop) {X Y : DrawnDiagram}
    (φ : formalKhTheory.obj X ⟶ formalKhTheory.obj Y)
    (φ' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y) : Prop :=
  ∃ f, P X Y f ∧ φ = (toKobUpToSign ℤ).map f ∧ φ' = normalised (col X) (col Y) f

/-- A map has one normalised class. -/
theorem IsNormalisedOf.unique {P Q} {X Y : DrawnDiagram}
    {φ : formalKhTheory.obj X ⟶ formalKhTheory.obj Y}
    {φ₁ φ₂ : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y}
    (h₁ : IsNormalisedOf col P φ φ₁) (h₂ : IsNormalisedOf col Q φ φ₂) : φ₁ = φ₂ := by
  obtain ⟨f, -, rfl, rfl⟩ := h₁
  obtain ⟨g, -, hfg, rfl⟩ := h₂
  exact normalised_congr (((Quotient.functor_map_eq_iff (signRel _) _ _).1 hfg).imp
    (fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩)
    fun h => ⟨HomotopyCategory.homotopyOfEq _ _ (h.trans (Functor.map_neg _).symm)⟩)

end Canon.LinkCobordism

end
