/-
The moves of Balsam and Kirillov keep the state sum of the cylinder.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderSumEnds

/-!
# Moves of decomposed cylinders and the state sum

The state sum of a decomposed cylinder is the operator of the cylinder exactly when it was so before
a move M1, M2 or M3, inside or on one of the ends.

## Main results

* `TuraevViro.DecomposedCylinder.Erases.isCylinderSum_iff`: one move.
* `TuraevViro.DecomposedCylinder.isCylinderSum_iff_of_eqvGen`: decompositions joined by moves.
-/

universe w s v u

namespace TuraevViro.DecomposedCylinder

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat BordismPresentation.StringNet
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {X Y : DecomposedCylinder σ}

/-- **One move**, inside or on one of the ends. -/
theorem Erases.isCylinderSum_iff (h : X.Erases Y) :
    IsCylinderSum r Dg X.source X.target X.cobordism ↔
      IsCylinderSum r Dg Y.source Y.target Y.cobordism := by
  cases h with
  | rename h =>
    exact exists_congr fun o => exists_congr fun o' => exists_congr fun f =>
      and_congr_right fun _ => h.isOperator_iff k r Dg
  | inside h =>
    exact exists_congr fun o => exists_congr fun o' => exists_congr fun f =>
      and_congr_right fun _ => h.isOperator_iff
  | sourceVertex W h he hE => exact isCylinderSum_subdivideSource_iff h he hE
  | targetVertex W h he hE => exact isCylinderSum_subdivideTarget_iff h he hE
  | sourceEdge W h hE => exact isCylinderSum_cutSource_iff h hE
  | targetEdge W h hE => exact isCylinderSum_cutTarget_iff h hE

/-- **Decompositions joined by moves.** -/
theorem isCylinderSum_iff_of_eqvGen (h : Relation.EqvGen Erases X Y) :
    IsCylinderSum r Dg X.source X.target X.cobordism ↔
      IsCylinderSum r Dg Y.source Y.target Y.cobordism := by
  induction h with
  | rel _ _ h => exact h.isCylinderSum_iff
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end TuraevViro.DecomposedCylinder
