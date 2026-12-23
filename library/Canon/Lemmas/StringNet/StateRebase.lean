/-
The state space of a cell decomposition for two choices of the first sides of the faces.
-/
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.SpaceRebase

/-!
# The state space and the first sides of the faces

The state space `StringNet.stateSpace` of a cell decomposition is defined with a first side
`base f` of every face `f`, from which the sides of `f` are read. This file gives the
isomorphism between the state spaces for two choices of first sides, which turns the colour of
every vertex around the vertex, and shows that the map to the string-net space carries it to
the isomorphism `StringNet.rebase` of the string-net spaces.

## Main results

* `StringNet.stateRebase`: the isomorphism between the state spaces for two choices of first
  sides of the faces.
* `StringNet.weightedDualGraphMap_comp_stateRebase`: the map from the state space to the
  string-net space commutes with the change of the first sides.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct DirectSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : F → D}

/-- Turning the colour of a vertex around the vertex, from the side `d` of its face to the side
`d'`, is a linear isomorphism of the spaces of vertex colours. -/
noncomputable def turnWalkLinear (A : D → C) {d d' : D} (h : M.face d = M.face d') :
    (𝟙_ C ⟶ listObj A (walk M d)) ≃ₗ[k] (𝟙_ C ⟶ listObj A (walk M d')) :=
  { turnWalk M A h with
    map_add' := fun ψ ψ' => turnList_add A _ _ _ _ ψ ψ'
    map_smul' := fun c ψ => turnList_smul A _ _ _ _ c ψ }

/-- The isomorphism between the summands of a labelling in the state spaces for two choices of
first sides of the faces: the colour of the vertex in every face is turned around the
vertex. -/
noncomputable def labelRebase (h : ∀ f, M.face (base f) = M.face (base' f))
    (l : E → SimpleClass C) : labelSpace k C M o base l ≃ₗ[k] labelSpace k C M o base' l :=
  PiTensorProduct.congr fun f => turnWalkLinear k (leg M o fun e => (l e).out) (h f)

/-- The value of the isomorphism of the summands on a tensor product of vertex colours. -/
theorem labelRebase_labelTprod (h : ∀ f, M.face (base f) = M.face (base' f))
    (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    labelRebase k o h l (labelTprod k M o base l ψ) =
      labelTprod k M o base' l fun f => turnWalk M (leg M o fun e => (l e).out) (h f) (ψ f) :=
  PiTensorProduct.congr_tprod _ ψ

/-- **The state space does not depend on the first sides of the faces.** For two choices
`base f` and `base' f` of a first side of every face `f`, the state spaces are isomorphic, by
the isomorphism that maps the summand of every labelling to itself and turns the colour of the
vertex in `f` around the vertex, from the side `base f` to the side `base' f`. -/
noncomputable def stateRebase (h : ∀ f, M.face (base f) = M.face (base' f)) :
    labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o base' :=
  LinearEquiv.ofBijective
    (stateSpaceMap (Equiv.refl (E → SimpleClass C)) fun l => (labelRebase k o h l).toLinearMap)
    (stateSpaceMap_bijective (Equiv.refl (E → SimpleClass C)) (labelRebase k o h))

/-- The value of the isomorphism of the state spaces on a tensor product of vertex colours in
the summand of a labelling. -/
theorem stateRebase_labelIncl_labelTprod (h : ∀ f, M.face (base f) = M.face (base' f))
    (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    stateRebase k o h (labelIncl k C M o base l (labelTprod k M o base l ψ)) =
      labelIncl k C M o base' l (labelTprod k M o base' l fun f =>
        turnWalk M (leg M o fun e => (l e).out) (h f) (ψ f)) := by
  refine (stateSpaceMap_labelIncl _ _ l _).trans ?_
  exact congrArg (labelIncl k C M o base' l) (labelRebase_labelTprod k o h l ψ)

/-- **The map from the state space to the string-net space commutes with the change of the
first sides of the faces**: for any weights `r` of the classes of simple objects, the
isomorphism `StringNet.stateRebase` of the state spaces followed by the map to the string-net
space is that map followed by the isomorphism `StringNet.rebase` of the string-net spaces. -/
theorem weightedDualGraphMap_comp_stateRebase (h : ∀ f, M.face (base f) = M.face (base' f))
    (r : SimpleClass C → k) :
    weightedDualGraphMap k M o base' r ∘ₗ (stateRebase k o h).toLinearMap =
      (rebase k o h).toLinearMap ∘ₗ weightedDualGraphMap k M o base r := by
  refine stateSpace_hom_ext fun l ψ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    stateRebase_labelIncl_labelTprod, weightedDualGraphMap_labelIncl_labelTprod,
    weightedDualGraphMap_labelIncl_labelTprod, map_smul, rebase_mk]

end StringNet
