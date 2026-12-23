import Canon.Lemmas.StringNet.Space
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The class of a coloured graph as a multilinear map

The class in the string-net space of a graph dual to a cell decomposition, with fixed colours on
its strands, is additive and homogeneous in the colour of each vertex. This file packages it as
a multilinear map in the colours of the vertices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The class in the string-net space of the graph dual to the cell decomposition with the
colours `X` on its strands, as a multilinear function of the colours of its vertices. -/
noncomputable def mkMultilinear (X : E → C) :
    MultilinearMap k (fun f : F => (𝟙_ C ⟶ boundaryWord M o base X f)) (space k C M o base) where
  toFun ψ := mk k M o base X ψ
  map_update_add' ψ f x y :=
    mk_add f (fun f' hf' => by simp only [Function.update_of_ne hf', and_self])
      (by simp only [Function.update_self])
  map_update_smul' ψ f c x :=
    mk_smul f c (fun f' hf' => by simp only [Function.update_of_ne hf'])
      (by simp only [Function.update_self])

/-- The value of the multilinear map of classes: the class of the coloured graph. -/
@[simp]
theorem mkMultilinear_apply (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mkMultilinear k M o base X ψ = mk k M o base X ψ :=
  rfl

end StringNet
