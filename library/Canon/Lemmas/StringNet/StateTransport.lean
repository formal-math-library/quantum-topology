/-
The state space for two orientations of the edges and two choices of first sides at once.
-/
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.Lemmas.StringNet.SpaceIndependent
import Canon.Lemmas.StringNet.StateReorient

/-!
# The state space and both auxiliary choices

The state space `StringNet.stateSpace` of a cell decomposition is written with an orientation of
the edges and a first side of every face. This file combines the isomorphisms
`StringNet.stateReorient` and `StringNet.stateRebase` into one isomorphism for both choices and
shows that it commutes with the maps to the string-net spaces and with the state sum of the
cylinder, for square roots of the dimensions that agree on dual objects.

## Main results

* `StringNet.stateReorientRebase`: the isomorphism for two orientations and two choices of
  first sides.
* `StringNet.weightedCylinderSum_comp_stateRebase`,
  `StringNet.weightedCylinderSum_comp_stateReorientRebase`: the state sum of the cylinder
  commutes with the changes of the auxiliary choices.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct DirectSum

section Transport

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsMultifusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- The isomorphism between the state spaces for two orientations of the edges and two choices
of first sides of the faces: the states are read for the other orientation, with dual labels on
the edges that turn round, and then the colour of every vertex is turned around the vertex. -/
noncomputable def stateReorientRebase (h : ∀ f, M.face (base f) = M.face (base' f)) :
    labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o' base' :=
  (stateReorient k M o o' base).trans (stateRebase k o' h)

/-- The map to the string-net spaces carries the change of both auxiliary choices of the states
to the change of both choices of the string nets, for weights that agree on dual classes. -/
theorem weightedDualGraphMap_comp_stateReorientRebase
    (h : ∀ f, M.face (base f) = M.face (base' f)) (r : SimpleClass C → k)
    (hr : ∀ a, r (SimpleClass.dual k a) = r a) :
    weightedDualGraphMap k M o' base' r ∘ₗ (stateReorientRebase k o o' h).toLinearMap =
      (reorientRebase k o o' h).toLinearMap ∘ₗ weightedDualGraphMap k M o base r := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun (weightedDualGraphMap_comp_stateReorient k M o o' base r hr) x
  have h2 := LinearMap.congr_fun (weightedDualGraphMap_comp_stateRebase k o' h r)
    (stateReorient k M o o' base x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  rw [stateReorientRebase, reorientRebase, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    h2, h1]

end Transport

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- **The state sum of the cylinder commutes with the change of the first sides of the faces**,
for square roots `r` of the dimensions of the simple objects: on string nets it is the product
of the operators `B_p`, which commute with that change. -/
theorem weightedCylinderSum_comp_stateRebase (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M.face (base' f) = f) (h : ∀ f, M.face (base f) = M.face (base' f))
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k M o base' r ∘ₗ (stateRebase k o h).toLinearMap =
      (stateRebase k o h).toLinearMap ∘ₗ weightedCylinderSum k M o base r := by
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  obtain ⟨L, hL, hmem⟩ := Finite.exists_univ_list V
  have h54 := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o
    base hbase r hr L hL hmem
  have h54' := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o
    base' hbase' r hr L hL hmem
  have hS := weightedDualGraphMap_comp_stateRebase k (C := C) o h r
  have hP : ∀ (L : List V) (x : space k C M o base),
      rebase k o h ((L.map (plaquette k (C := C) M o base)).prod x) =
        (L.map (plaquette k (C := C) M o base')).prod (rebase k o h x) := by
    intro L
    induction L with
    | nil => intro x; rfl
    | cons p L ih =>
      intro x
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
        Module.End.mul_apply, rebase_plaquette, ih]
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base' hbase' r
    (ne_zero_of_sq_eq_scalarDim k r hr)).1 ?_
  have e1 := LinearMap.congr_fun h54' (stateRebase k o h x)
  have e2 := LinearMap.congr_fun hS x
  have e3 := LinearMap.congr_fun hS (weightedCylinderSum k M o base r x)
  have e4 := LinearMap.congr_fun h54 x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e1 e2 e3 e4 ⊢
  rw [e1, e2, e3, e4, hP]

/-- **The state sum of the cylinder commutes with the change of both auxiliary choices**, for
square roots `r` of the dimensions that agree on dual classes. -/
theorem weightedCylinderSum_comp_stateReorientRebase (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M.face (base' f) = f) (h : ∀ f, M.face (base f) = M.face (base' f))
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hr' : ∀ a, r (SimpleClass.dual k a) = r a) :
    weightedCylinderSum k M o' base' r ∘ₗ (stateReorientRebase k o o' h).toLinearMap =
      (stateReorientRebase k o o' h).toLinearMap ∘ₗ weightedCylinderSum k M o base r := by
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun
    (weightedCylinderSum_comp_stateReorient k M o o' base hbase r hr hr') x
  have h2 := LinearMap.congr_fun
    (weightedCylinderSum_comp_stateRebase k o' hbase hbase' h r hr)
    (stateReorient k M o o' base x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 ⊢
  rw [stateReorientRebase, LinearEquiv.trans_apply, h2, h1, LinearEquiv.trans_apply]

end Cylinder

end StringNet
