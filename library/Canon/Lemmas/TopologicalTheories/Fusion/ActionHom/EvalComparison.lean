/-
The comparison of evaluation of alpha induction as a mate.
-/
import Canon.Lemmas.Bicategory.InverseMate
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairEval
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation

/-!
# The comparison of evaluation

* `FarTopology.Fusion.evalComparison_regularAct`: on alpha induction it is `evalMate`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open ModuleTwoCategory (regular)

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}
  {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (c m x y : B)

/-- **The comparison of evaluation is the mate of the associativity cell.** -/
theorem evalComparison_regularAct :
    (regularAct x H).evalComparison y c m = evalMate H c m x y ≪≫ α_ _ _ _ := by
  refine congrArg (fun e => e ≪≫ α_ _ _ _) ?_
  exact IsInverseSquare.symm_eq_mateSquare ((regularAct x H).evalSquare_spec y c m)
    (actCounit (regular MB) c m (MB.tensorObj x y))
    (actAdjunction (regular MB) c m (MB.tensorObj x y)).right_triangle

end FarTopology.Fusion

end
