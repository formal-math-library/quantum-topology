import Canon.Lemmas.StringNet.StateSpace
import Canon.StringNet.DualGraphMap

/-!
# The map from the state space to string nets on generators

The value of `StringNet.weightedDualGraphMap` on a tensor product of vertex colours in the summand
of a labelling, the form in which the map is used.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct DirectSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- The map from the state space to the string-net space sends the tensor product of the vertex
colours `ψ f`, in the summand of the labelling `l`, to the class of the dual graph coloured by
the representatives of `l` and by `ψ`, times the product of the numbers `r (l e)` over the
edges. -/
@[simp]
theorem weightedDualGraphMap_labelIncl_labelTprod (r : SimpleClass C → k) (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    weightedDualGraphMap k M o base r (labelIncl k C M o base l (labelTprod k M o base l ψ)) =
      (∏ᶠ e, r (l e)) • mk k M o base (fun e => (l e).out) ψ := by
  classical
  refine (DirectSum.toModule_lof k l (labelTprod k M o base l ψ)).trans ?_
  exact congrArg (fun x : space k C M o base => (∏ᶠ e, r (l e)) • x)
    (PiTensorProduct.lift.tprod ψ)

end StringNet
