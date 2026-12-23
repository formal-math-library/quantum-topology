import Canon.Lemmas.StringNet.DiscAdjunct
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# From the state space of an extended surface to string nets

A vector of the state space of a cell decomposition of an extended surface colours the graph
dual to the decomposition, as for a surface without embedded discs
(`StringNet.weightedDualGraphMap`). The vertex colour of an embedded disc coloured by the dual
of an object `X` of the Drinfeld centre gives the vertex of a string net with the boundary
value `X` (`StringNet.discAdjunct`), so the state space of the surface whose discs are coloured
by the duals of the boundary values maps to the string-net space of the surface with these
boundary values.

## Main definitions

* `StringNet.extendedWeightedDualGraphMap`: the map from the state space of the extended
  surface with the dual colours to the string-net space, with any weights of the labels.

## Main statements

* `StringNet.extendedWeightedDualGraphMap_discLabelIncl`: the value of the map on the summand
  of a labelling.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))

/-- The map from the state space of the cell decomposition `M` of an extended surface whose
embedded discs are coloured by the duals of the objects `Y f` of the Drinfeld centre to the
string-net space of the surface with the boundary values `Y f`, without the vertices of `M`,
with weights given by any function `r` on the classes of simple objects. A tensor product of
vertex colours `ψ f`, one for every face, in the summand of the labelling `l`, goes to the
class of the graph dual to the decomposition with the representative of `l e` on the strand
across every edge `e` and, at the vertex in every face `f`, the vertex that `ψ f` gives
(`StringNet.discAdjunct`): `ψ f` for an ordinary 2-cell and its mate for an embedded disc,
multiplied by the product over the edges `e` of `r (l e)`. Without embedded discs it is
`StringNet.weightedDualGraphMap`. -/
noncomputable def extendedWeightedDualGraphMap (r : SimpleClass C → k) :
    extendedStateSpace k C M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) →ₗ[k]
      extendedSpace k C M o base.1 Y :=
  open Classical in
  DirectSum.toModule k (E → SimpleClass C) (extendedSpace k C M o base.1 Y) fun l =>
    (∏ᶠ e : E, r (l e)) • discGraphClass k M o base.1 Y fun e => (l e).out

/-- The map from the state space of an extended surface to the string-net space is, on the
summand of the labelling `l`, the class of the string net coloured by the representatives of
`l` (`StringNet.discGraphClass`) times the product of the numbers `r (l e)` over the edges. -/
theorem extendedWeightedDualGraphMap_discLabelIncl (r : SimpleClass C → k)
    (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ discWord ((Y f).map fun X => (Xᘁ : DrinfeldCenter C))
      (boundaryWord M o base.1 (fun e => (l e).out) f))) :
    extendedWeightedDualGraphMap k M o base Y r
        (discLabelIncl k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) l x) =
      (∏ᶠ e, r (l e)) • discGraphClass k M o base.1 Y (fun e => (l e).out) x := by
  classical
  exact DirectSum.toModule_lof k
    (M := fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base
      (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) fun e => (l e).out) l x

end StringNet
