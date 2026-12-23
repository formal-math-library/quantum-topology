/-
The duals on the spaces of 3-morphisms obey the laws of a Gray category with duals.
-/
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.Lemmas.Supplements.DefectGray.LimitRealisation

/-!
# Duals on the compatible families of a defect theory

The diagrams with folds have a dual of every word and of every sequence, and a fold of every word.
Together with 3-morphisms that agree with a theory on the cubes bent into an arch, on those bent
into a valley and on the balls in which a Z is pulled straight, they form a linear Gray category
with duals.

## Main definitions

* `Supplements.DefectGray.dualOperationsOf`: the operations with given evaluations, coevaluations
  and triangulators.

## Main results

* `Supplements.DefectGray.isLinearGrayCategoryWithDuals_dualOperationsOf`: they form a linear Gray
  category with duals if the given 3-morphisms agree with the theory.
-/

noncomputable section

open CategoryTheory DefectTQFT DefectTQFT.TensorValue FurtherTheory.SphereValues

namespace Supplements.DefectGray

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {k : Type v} [Field k]
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
  (ev : ∀ {a b : D.reading.data.D3} {f g : SurfaceWord D.reading.data a b}
    (X : FoldedSequence f g),
    threeMorphisms FoldedLabel.glyph Z (X.comp (FoldedSequence.dagger X)) .nil)
  (coev : ∀ {a b : D.reading.data.D3} {f g : SurfaceWord D.reading.data a b}
    (X : FoldedSequence f g),
    threeMorphisms FoldedLabel.glyph Z .nil (StepSequence.comp (FoldedSequence.dagger X) X))
  (triangulator : ∀ {a b : D.reading.data.D3} (f : SurfaceWord D.reading.data a b),
    threeMorphisms FoldedLabel.glyph Z (FoldedSequence.zorro f) (FoldedSequence.straight f))

/-- The operations on the diagrams with folds that have given evaluations, coevaluations and
triangulators. -/
abbrev dualOperationsOf : GrayDualOperations.{max u v, u, u, u} k False where
  toGrayOperations := diagramOperations (A := D.reading) FoldedLabel.isLineOrFold_glyph Z
  sharp := SurfaceWord.reverse
  dagger X := FoldedSequence.dagger X
  ev := ev
  coev := coev
  fold f := FoldedSequence.coev f
  zorro f := FoldedSequence.zorro f
  straight f := FoldedSequence.straight f
  zorro_eq f := FoldedSequence.zorro_eq_cast f
  straight_eq f := FoldedSequence.straight_eq_cast f
  triangulator := triangulator

variable {Z ev coev triangulator}
  (hev : ∀ {a b : D.reading.data.D3} {f g : SurfaceWord D.reading.data a b}
    (X : FoldedSequence f g) r (V : DefectBordism (DefectObj.empty D) r.obj),
    V.IsBall (evMark X) ![1, 1, 1] r.chart → (ev X).1 r = vec Z V.toHom)
  (hcoev : ∀ {a b : D.reading.data.D3} {f g : SurfaceWord D.reading.data a b}
    (X : FoldedSequence f g) r (V : DefectBordism (DefectObj.empty D) r.obj),
    V.IsBall (coevMark X) ![1, 1, 1] r.chart → (coev X).1 r = vec Z V.toHom)
  (htriangulator : ∀ {a b : D.reading.data.D3} (f : SurfaceWord D.reading.data a b) r
    (V : DefectBordism (DefectObj.empty D) r.obj),
    V.IsStraighteningBall f r.chart → (triangulator f).1 r = vec Z V.toHom)

include hev hcoev htriangulator in
/-- Evaluations, coevaluations and triangulators that agree with a theory on all arches, valleys and
straightening balls make the diagrams with folds and their 3-morphisms a linear Gray category with
duals. -/
theorem isLinearGrayCategoryWithDuals_dualOperationsOf :
    (dualOperationsOf Z ev coev triangulator).IsLinearGrayCategoryWithDuals := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  let r {a b} {f g : SurfaceWord D.reading.data a b} (X Y : FoldedSequence f g) :=
    sphere P.toPresentation FoldedLabel.isLineOrFold_glyph X Y
  exact (limitCopy Z FoldedLabel.isLineOrFold_glyph
    P.toPresentation).isLinearGrayCategoryWithDuals
    (O := P.dualOperations (k := ULift.{u} k) (Z ⋙ liftModules.{u} k))
    (fun X => congrArg ULift.up (hev X (r _ _) _ (P.evBall_isBall X)))
    (fun X => congrArg ULift.up (hcoev X (r _ _) _ (P.coevBall_isBall X)))
    (fun f => congrArg ULift.up (htriangulator f (r _ _) _ (P.triangulatorBall_isBall f)))
    (P.isLinearGrayCategoryWithDuals_of
      (P.toPresentation.isCoherent FoldedLabel.isLineOrFold_glyph) (fun X Y => P.coevBall_comp X Y)
      (fun hB _ _ _ _ X Y => P.isTurnedShell_mate hB X Y) (Z ⋙ liftModules.{u} k))

end Supplements.DefectGray

end
