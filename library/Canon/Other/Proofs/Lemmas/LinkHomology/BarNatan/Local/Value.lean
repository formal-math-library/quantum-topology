import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Independence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# The values of stretches in formal Khovanov complexes

In the theory of formal Khovanov complexes up to homotopy and sign a column of degree `d` is given
the maps of the column by generators over its disc of degree `d`, shifted by the signs of the
crossings there, and a change of drawing the class of the formal map of its relabelling. So a
stretch of time cut into elementary columns has as value the composite of these.

## Main definitions

* `LinkCobordism.formalKhTheory`: the theory;
* `LinkCobordism.HasValueWithin`, `LinkCobordism.HasValue`, `LinkCobordism.HasSmallValues`,
  `LinkCobordism.ColumnsAbsorb`, `LinkCobordism.IsStableValue`: its values and their properties.
-/

noncomputable section

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology

/-- The theory of formal Khovanov complexes up to homotopy and sign. -/
abbrev formalKhTheory : ColumnTheory (KobUpToSign ℤ) where
  obj X := X.undottedBracket ℤ
  IsColumnMap K d φ := ∃ g, IsDegreeGenerator (d + K.signShift) g ∧ φ = K.map g
  IsRelabelMap {X Y} M φ := ∃ ψ, (MovieStep.relabel M).IsFormalStepMap ℤ
    X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram ψ ∧
      φ = (toKobUpToSign ℤ).map ψ

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The value of a stretch by columns allowed by `P`, in formal Khovanov complexes. -/
abbrev HasValueWithin (P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop) (a : ℝ) (X : DrawnDiagram) (b : ℝ)
    (Y : DrawnDiagram) (φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ) : Prop :=
  formalKhTheory.HasValueWithin T P a X b Y φ

/-- The value by columns of any sort, in formal Khovanov complexes. -/
abbrev HasValue (a : ℝ) (X : DrawnDiagram) (b : ℝ) (Y : DrawnDiagram)
    (φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ) : Prop :=
  T.HasValueWithin (fun _ _ _ _ => True) a X b Y φ

/-- Every stretch has values by arbitrarily small columns. -/
abbrev HasSmallValues : Prop :=
  formalKhTheory.HasSmallValues T

/-- Sufficiently small columns over the time of an elementary column compose to its map. -/
abbrev ColumnsAbsorb : Prop :=
  formalKhTheory.ColumnsAbsorb T

/-- The stable values, in formal Khovanov complexes. -/
abbrev IsStableValue (a : ℝ) (X : DrawnDiagram) (b : ℝ) (Y : DrawnDiagram)
    (φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ) : Prop :=
  formalKhTheory.IsStableValue T a X b Y φ

end Canon.LinkCobordism

end
