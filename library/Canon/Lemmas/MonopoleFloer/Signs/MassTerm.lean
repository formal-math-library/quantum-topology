/-
Terms for which the linearised monopole equations over a line have unique solutions.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorReferences
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OppositeGreen

/-!
# A term with unique solutions

At a large constant spinor the linearised monopole equations over a cylinder have unique solutions.
So there is a symmetric term of order zero with this property. We choose one for each slice.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.massTerm`: the term.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isSymmetric_massTerm`,
  `FurtherProofs.MonopoleKnot.DataPath.isInvertible_massTerm`: its properties.
* `FurtherProofs.MonopoleKnot.DataPath.adjoint_oppositeOperator_massTerm`: the Green operator
  which is read backwards.
-/

open ContinuousLinearMap (adjoint)
open FurtherProofs.InstantonKnot (oppositeOperator)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A symmetric term of order zero for which the linearised monopole equations over a line have
unique solutions. -/
def SliceDatum.massTerm (D : SliceDatum) : D.ZeroTerm :=
  Classical.epsilon fun β => β.toLinearMap.IsSymmetric ∧ (D.line (.const ℝ β)).IsInvertible

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (v : V)

private theorem massTerm_spec : (P.datum v).massTerm.toLinearMap.IsSymmetric ∧
    ((P.datum v).line (.const ℝ (P.datum v).massTerm)).IsInvertible :=
  (P.exists_isMovingLimit (isCompact_singleton (x := v))).elim fun r hr =>
    Classical.epsilon_spec (p := fun β : (P.datum v).ZeroTerm =>
      β.toLinearMap.IsSymmetric ∧ ((P.datum v).line (.const ℝ β)).IsInvertible)
        ⟨_, hr.2 ⟨v, rfl⟩, (r ⟨v, rfl⟩).isInvertible_line⟩

theorem isSymmetric_massTerm : (P.datum v).massTerm.toLinearMap.IsSymmetric :=
  (P.massTerm_spec v).1

theorem isInvertible_massTerm :
    ((P.datum v).line (.const ℝ (P.datum v).massTerm)).IsInvertible :=
  (P.massTerm_spec v).2

/-- The Green operator of the chosen term, which is read backwards. -/
theorem adjoint_oppositeOperator_massTerm :
    adjoint (oppositeOperator ((P.datum v).green (P.datum v).massTerm)) =
      -(P.datum v).green (P.datum v).massTerm :=
  (P.datum v).adjoint_oppositeOperator_green (P.isSymmetric_massTerm v) (P.isInvertible_massTerm v)

end DataPath

end FurtherProofs.MonopoleKnot
