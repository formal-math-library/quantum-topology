/-
The class of a pure tensor of vertex colours is the class of the coloured graph.
-/
import Canon.Lemmas.StringNet.GraphBimodule

/-!
# The class of a pure tensor of vertex colours

The string-net space of a surface with a cell decomposition is the target of two maps: the
class `StringNet.mk` of a coloured graph given by its vertex colours, and the linear map
`StringNet.graphClass` on the tensor product of the spaces of vertex colours over the faces.
They agree on pure tensors (`StringNet.graphClass_toMixedSpace_tprod`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory

section Graph

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f) [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
/-- The class of the pure tensor of the vertex colours of a coloured graph is the class of the
graph. -/
theorem graphClass_toMixedSpace_tprod (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    graphClass k M o base X (toMixedSpace k M o base X (PiTensorProduct.tprod k ψ)) =
      mk k M o base X ψ := by
  rw [toMixedSpace_tprod, ← mk_eq_graphClass]

end Graph

end StringNet
