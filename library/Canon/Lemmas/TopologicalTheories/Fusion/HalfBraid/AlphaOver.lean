/-
The associativity cell of alpha induction lies over itself along module endofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaClosed
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.OmegaOver

/-!
# Alpha induction over itself

For an endofunctor `F` of the module of augmented objects the associativity cell of alpha
induction at `F m` lies over that at `m`.

* `FarTopology.Fusion.overCell_algActω`: the statement.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {t : e ⟶ e}
  {μ : t ≫ t ⟶ t} {η : 𝟙 e ⟶ t} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (F : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η))

set_option backward.isDefEq.respectTransparency false in
include hsh in
/-- **The associativity cell of alpha induction lies over itself.** -/
theorem overCell_algActω (x a b : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (passSquare F β x (MB.tensorObj a b) m)
        (actSquare F (𝟙 x) (F.ω a b m).symm))
      (F.toPseudofunctor.compOver (assocAt F a b (F.χApp x m))
        (F.toPseudofunctor.compOver (actSquare F (𝟙 a) (passSquare F β x b m))
          (passAt F β x a (F.χApp b m))))
      ((algActFunctor H x).ω a b (F.obj m)).hom ((algActFunctor H x).ω a b m).hom := by
  let A := algModule MB μ η
  have hX : Bicategory.IsEquivalence
      (actInvApp A x a (A.actObj b m) ≫ actInvApp A (MB.tensorObj x a) b m) :=
    IsEquivalence.comp ⟨_, ⟨(actCounit A x a (A.actObj b m)).symm⟩,
        ⟨(A.assocUnit x a (A.actObj b m)).symm⟩⟩
      ⟨_, ⟨(actCounit A (MB.tensorObj x a) b m).symm⟩,
        ⟨(A.assocUnit (MB.tensorObj x a) b m).symm⟩⟩
  refine Pseudofunctor.OverCell.of_whiskerRight
    (nx' := F.toPseudofunctor.compOver (liftAt F x a (F.χApp b m))
      (liftCell F (MB.tensorObj x a) b m)) hX ?_
  exact LegsComm.of_eq (overCell_omegaPost F β H x a b m)
    (algActFunctor_ω_eq H hsh x a b (F.obj m)).symm
    (congrArg F.map₂ (algActFunctor_ω_eq H hsh x a b m).symm)

end FarTopology.Fusion

end
