import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CompositeAssociativity
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.Glue
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction

/-!
# A glued collage is a diagram of the Morita 3-category

Compositions through the junction are universal by definition of a tail, and all others follow as
relative tensor products are associative.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {I : Type} [Preorder I]

namespace Collage

variable {P : Type} [Preorder P]

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

/-- Composition with the category of the second point is universal. -/
theorem isRelativeTensor_rightAction (B : Collage k P) (i j : P) (h : i ≤ j) :
    (B.balanced h (le_refl j)).IsRelativeTensor := by
  have := B.monoidalPreadditive i
  have := B.monoidalPreadditive j
  exact isRelativeTensor_rightActionBalanced k (B.Cell i i le_rfl)
      (B.Cell j j le_rfl) (B.Cell i j h)

end Collage

namespace Tail

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- Composition through the junction is universal. -/
theorem glue_universal_junction (x : WithTop I) :
    (T.glue.balanced (i := (x : WithTop (WithTop I))) (j := ((⊤ : WithTop I) : WithTop (WithTop I)))
      (l := ⊤) (WithTop.coe_le_coe.2 le_top) le_top).IsRelativeTensor :=
  T.productTop_universal x

/-- A glued collage is a diagram of the Morita 3-category when the given collage and the two last
points are. -/
theorem isMoritaDiagram_glue (hB : B.IsMoritaDiagram)
    (hend : (T.glue.restrict (lastPoints I)).IsMoritaDiagram) : T.glue.IsMoritaDiagram where
  rigid
    | some x => hB.rigid x
    | none => hend.rigid none
  universal {i j l} h h' :=
    match i, j, l, h, h' with
    | some _, some _, some _, h, h' =>
      hB.universal (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some x, some y, none, h, _ =>
      Collage.isRelativeTensor_of_through (B := T.glue) (h₁ := h)
        (h₂ := WithTop.coe_le_coe.2 le_top) (h₃ := le_top)
        (hB.universal (WithTop.coe_le_coe.1 h) le_top) (T.glue_universal_junction y)
        (T.glue_universal_junction x)
    | some x, none, none, h, _ => T.glue.isRelativeTensor_rightAction (some x) none h
    | none, none, none, _, _ => hend.universal (i := none) (j := none) (l := none) le_rfl le_rfl
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

end Tail

end Canon

end
