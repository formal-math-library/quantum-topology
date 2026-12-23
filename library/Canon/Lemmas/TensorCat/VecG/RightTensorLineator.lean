import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor

/-!
# The tensor product on the right as a module functor

* `TensorCat.rightTensorLineator X`: `- ⊗ X` commutes with the left action by the associator.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- The tensor product on the right with an object commutes with the left action by the
associator. -/
@[instance_reducible]
def rightTensorLineator {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    (tensorRight X).LeftLinear C :=
  FiniteModules.leftLinearOfLineator (tensorRight X) (fun c m => (α_ c m X).symm)
    (fun f m => by simp) (fun c _ _ f => by simp) (fun c c' m => by simp)
    (fun m => by simp)

end TensorCat

end
