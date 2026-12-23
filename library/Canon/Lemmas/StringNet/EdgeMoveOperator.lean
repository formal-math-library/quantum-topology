import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.EdgeAddEraseTensor
import Canon.Lemmas.StringNet.LabelSum
import Canon.StringNet.EdgeMove

/-!
# The slab operators of the erasure of an edge and the string-net spaces

When an edge with two different faces on its sides is erased from a cell decomposition, the
state-sum operators `StringNet.weightedEraseEdge` and `StringNet.weightedAddEdge` between the
two state spaces correspond, under the maps `StringNet.weightedDualGraphMap` to the string-net
spaces, to the map `StringNet.eraseEdgeNet` that reads a graph dual to the old decomposition as a
graph dual to the new one.

## Main results

* `StringNet.eraseEdgeNet_mk`: the value of `StringNet.eraseEdgeNet` on the class of a graph.
* `StringNet.weightedEraseEdge_labelIncl`: the value of `StringNet.weightedEraseEdge` on the
  summand of a labelling.
* `StringNet.weightedDualGraphMap_comp_weightedEraseEdge`: the operator of the erasure, followed by
  the map to string nets, is the map to string nets followed by `StringNet.eraseEdgeNet`.
* `StringNet.weightedEraseEdge_comp_weightedAddEdge`: the operator of the addition of an edge
  followed by the operator of its erasure is the identity.
* `StringNet.eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge`: the operator of the
  addition, followed by the map to string nets and by `StringNet.eraseEdgeNet`, is the map to
  string nets.
-/

universe w v u t

namespace CombinatorialMapB.IsEdgeErasure

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- The product of a function over the edges of a map is its value at an erased edge times the
product over the edges of the map without that edge. -/
theorem mul_finprod_edgeMap {A : Type*} [CommMonoid A] (h : M.IsEdgeErasure M' ι d)
    (a : E → A) : a (M.edge d) * ∏ᶠ e', a (h.edgeMap e') = ∏ᶠ e, a e := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  rw [← finprod_mem_univ a, ← Set.union_compl_self {M.edge d}, ← h.range_edgeMap,
    finprod_mem_union (by
      rw [h.range_edgeMap]
      exact disjoint_compl_right) (Set.toFinite _) (Set.toFinite _),
    finprod_mem_singleton, finprod_mem_range h.edgeMap_injective]

end CombinatorialMapB.IsEdgeErasure

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Erase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The map of string-net spaces of the erasure of an edge sends the class of a coloured graph
to the class of the graph with the strand across the erased edge contracted. -/
@[simp]
theorem eraseEdgeNet_mk (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' (mk k M o base X ψ) =
      mk k M' o' base' (fun e => X (h.edgeMap e)) (eraseEdgeVertex h ho hd hd' hbase X ψ) :=
  lift_mk _ _ _ _ X ψ

/-- The state-sum operator of the erasure of an edge on the summand of a labelling `l`: the
vertex colours of the two faces at the erased edge are composed along the label of the edge,
in the summand of the restriction of `l`, times the number `r (l e)` of the erased edge `e`. -/
theorem weightedEraseEdge_labelIncl (r : SimpleClass C → k) (l : E → SimpleClass C)
    (x : ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) :
    weightedEraseEdge k h ho hd hd' hbase hbase' r (labelIncl k C M o base l x) =
      r (l (M.edge d)) • labelIncl k C M' o' base' (fun e => l (h.edgeMap e))
        (eraseEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out) x) := by
  classical
  exact DirectSum.toModule_lof
    (M := fun l : E → SimpleClass C => ⨂[k] f : F,
      (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) k l x

/-- **The operator of the erasure of an edge and string nets.** The state-sum operator of the
erasure of an edge, followed by the map from the state space of the new map to its string-net
space, is the map from the state space of the old map to its string-net space followed by the
map that reads a graph dual to the old map as a graph dual to the new one. -/
theorem weightedDualGraphMap_comp_weightedEraseEdge (r : SimpleClass C → k) :
    weightedDualGraphMap k M' o' base' r ∘ₗ weightedEraseEdge k h ho hd hd' hbase hbase' r =
      eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r := by
  refine stateSpace_hom_ext fun l ψ => ?_
  have key := weightedEraseEdge_labelIncl k h ho hd hd' hbase hbase' r l
    (PiTensorProduct.tprod k ψ)
  rw [eraseEdgeTensor_tprod] at key
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weightedDualGraphMap_labelIncl_labelTprod,
    map_smul, eraseEdgeNet_mk]
  refine (congrArg (weightedDualGraphMap k M' o' base' r) key).trans ?_
  rw [map_smul]
  refine (congrArg (fun y => r (l (M.edge d)) • y)
    (weightedDualGraphMap_labelIncl_labelTprod r (fun e => l (h.edgeMap e))
      (eraseEdgeVertex h ho hd hd' hbase (fun e => (l e).out) ψ))).trans ?_
  rw [smul_smul, h.mul_finprod_edgeMap fun e => r (l e)]

end Erase

section Add

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

/-- The state-sum operator of the addition of an edge on a vector: the sum over the labellings
`l` of the edges of `M` of the component of the vector in the summand of the restriction of
`l`, cut along the new edge, in the summand of `l`, times the number `r (l e)` of the new
edge `e`. -/
theorem weightedAddEdge_apply [Fintype (E → SimpleClass C)] (r : SimpleClass C → k)
    (y : labelSumSpace k C M' o' base') :
    weightedAddEdge k h ho hd hd' hbase hbase' r y =
      ∑ l : E → SimpleClass C, r (l (M.edge d)) •
        labelIncl k C M o base l (addEdgeTensor k h ho hd hd' hbase hbase' (fun e => (l e).out)
          (labelProj k C M' o' base' (fun e => l (h.edgeMap e)) y)) := by
  rw [weightedAddEdge, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  rfl

/-- **Adding an edge and erasing it again.** The state-sum operator of the addition of an
edge across a face of a cell decomposition, followed by the operator of the erasure of that
edge, is the identity of the state space. Here `r i` is a square root of the dimension of the
simple object `i`. -/
theorem weightedEraseEdge_comp_weightedAddEdge (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ
        weightedAddEdge k h ho hd hd' hbase hbase' r = LinearMap.id := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinE : Finite E := Finite.of_surjective M.edge M.edge_surjective
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite E
  refine stateSpace_hom_ext fun l' ψ => ?_
  change weightedEraseEdge k h ho hd hd' hbase hbase' r
      (weightedAddEdge k h ho hd hd' hbase hbase' r
        (labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ))) =
    labelIncl k C M' o' base' l' (PiTensorProduct.tprod k ψ)
  refine (congrArg _ (weightedAddEdge_apply k h ho hd hd' hbase hbase' r _)).trans ?_
  refine (map_sum _ _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
    (sum_scalarDim_smul_labelIncl_eraseEdgeTensor_addEdgeTensor k h ho hd hd' hbase hbase'
      l' ψ)
  rw [map_smul, weightedEraseEdge_labelIncl, smul_smul, ← sq, hr]

/-- **The operator of the addition of an edge and string nets.** The state-sum operator of the
addition of an edge, followed by the map from the state space of the map with the edge to its
string-net space and by the map that reads a graph dual to the map with the edge as a graph
dual to the map without it, is the map from the state space of the map without the edge to
its string-net space. Here `r i` is a square root of the dimension of the simple object
`i`. -/
theorem eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ weightedDualGraphMap k M o base r ∘ₗ
        weightedAddEdge k h ho hd hd' hbase hbase' r = weightedDualGraphMap k M' o' base' r := by
  rw [← LinearMap.comp_assoc, ← weightedDualGraphMap_comp_weightedEraseEdge, LinearMap.comp_assoc,
    weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr, LinearMap.comp_id]

end Add

end StringNet
