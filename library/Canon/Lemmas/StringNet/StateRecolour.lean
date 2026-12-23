/-
The state space for other choices, on the summand of a labelling.
-/
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.Recolour
import Canon.Lemmas.StringNet.ReorientRebase
import Canon.Lemmas.StringNet.StateTransport

/-!
# The state space for other choices, on the summands

On the summand of a labelling, the isomorphism `StringNet.stateReorientRebase` between the state
spaces for two orientations of the edges and two choices of first sides changes the colour of every
vertex. It does nothing when the choices are the same.

## Main results

* `StringNet.stateReorientRebase_labelIncl`: the isomorphism on a summand.
* `StringNet.stateReorientRebase_self`: the isomorphism for the same choices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Summand

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsMultifusion k C] {D V E F : Type t} [Finite D]
  (M : CombinatorialMapB D V E F) (o o' : Orientation M)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The dual label on the edges on which the orientations differ. -/
theorem reverseLabel_eq_cond (l : E → SimpleClass C) (e : E) :
    reverseLabel k M o o' l e = cond (agree M o o' e) (l e) (SimpleClass.dual k (l e)) := by
  cases he : agree M o o' e
  · exact reverseLabel_of_agree_eq_false k M o o' l he
  · exact reverseLabel_of_agree k M o o' l he

/-- **The change of the choices on the summand of a labelling** changes the colour of every
vertex. -/
theorem stateReorientRebase_labelIncl (base base' : {b : F → D // ∀ f, M.face (b f) = f})
    (l : E → SimpleClass C) (x : ⨂[k] f, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l e).out) f) :
    stateReorientRebase k o o' (fun f => (base.2 f).trans (base'.2 f).symm)
        (labelIncl k C M o base.1 l x) =
      labelIncl k C M o' base'.1 (reverseLabel k M o o' l)
        (PiTensorProduct.map (fun f =>
          (recolour k M (reverseOutIso k M o o' l) base base' f).toLinearMap) x) := by
  refine LinearMap.congr_fun (f := (stateReorientRebase k o o' fun f =>
      (base.2 f).trans (base'.2 f).symm).toLinearMap ∘ₗ labelIncl k C M o base.1 l)
    (g := labelIncl k C M o' base'.1 (reverseLabel k M o o' l) ∘ₗ PiTensorProduct.map fun f =>
      (recolour k M (reverseOutIso k M o o' l) base base' f).toLinearMap)
    (labelSpace_hom_ext fun ψ => ?_) x
  refine Eq.trans ?_ (congrArg (labelIncl k C M o' base'.1 _) (PiTensorProduct.map_tprod _ ψ)).symm
  refine ((congrArg (stateRebase k o' _) (stateReorient_labelIncl_labelTprod k M o o' _ l ψ)).trans
    (stateRebase_labelIncl_labelTprod k o' _ _ _)).trans ?_
  refine congrArg (labelIncl k C M o' base'.1 _) (congrArg _ (funext fun f => ?_))
  exact (turnWalk_comp_listMap _ _ _).trans (recolour_eq k M _ base base' f (ψ f)).symm

end Summand

/-- The isomorphism for the same choices does nothing. -/
theorem stateReorientRebase_self (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (x : labelSumSpace k C M o base.1) :
    stateReorientRebase k o o (fun f => (base.2 f).trans (base.2 f).symm) x = x := by
  refine (bijective_weightedDualGraphMap k M o base.1 base.2 (fun _ => 1)
    fun _ => one_ne_zero).injective ?_
  exact (LinearMap.congr_fun (weightedDualGraphMap_comp_stateReorientRebase k o o
    (fun f => (base.2 f).trans (base.2 f).symm) (fun _ => 1) fun _ => rfl) x).trans
      (reorientRebase_self k o _ _)

end StringNet
