/-
The state sums of the erasure of an edge and the state sums of the cylinders.
-/
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.EdgeMoveOperator
import Canon.Lemmas.StringNet.EdgeNetBijective
import Canon.Lemmas.StringNet.EdgeNetLoops
import Canon.Lemmas.StringNet.MoveClosed

/-!
# Erasing an edge: the state sums of the move and of the cylinders

Let `M'` be a cell decomposition `M` of a closed oriented surface with an edge between two
different faces erased, `A` and `A'` the state-sum operators of the cylinders over `M` and
`M'`, and `G` and `H` the state-sum operators of the 3-cell of the erasure of the edge and of
its inverse. The state sum of the cylinder from `M` to `M'` is `G ∘ A` and that of the cylinder
from `M'` to `M` is `H ∘ A'`. This file proves that these state sums compose as the cylinders
do, for a spherical fusion category over an algebraically closed field of characteristic zero
and square roots `r i` of the dimensions of the simple objects.

## Main statements

* `StringNet.weightedCylinderSum_comp_weightedCylinderSum`: `A ∘ A = A`, the state-sum operator of a
  cylinder is a projector (Balsam and Kirillov, Theorem 4.4 (3)).
* `StringNet.weightedAddEdge_comp_weightedEraseEdge`: `H ∘ G = id`; with
  `StringNet.weightedEraseEdge_comp_weightedAddEdge` the operators `G` and `H` are inverse to
  each other.
* `StringNet.weightedEraseEdge_comp_weightedCylinderSum`,
  `StringNet.weightedAddEdge_comp_weightedCylinderSum`: `G ∘ A = A' ∘ G` and `H ∘ A' = A ∘ H`.
* `StringNet.addEdge_comp_cylinder_comp_eraseEdge_comp_cylinder`,
  `StringNet.eraseEdge_comp_cylinder_comp_addEdge_comp_cylinder`:
  `(H ∘ A') ∘ (G ∘ A) = A` and `(G ∘ A) ∘ (H ∘ A') = A'`, so the state sums of the two
  cylinders between `M` and `M'` are inverse isomorphisms of the ranges of `A` and `A'`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- **The state-sum operator of the cylinder is a projector** (Balsam and Kirillov,
Theorem 4.4 (3)). Here `r i` is a square root of the dimension of the simple object `i`. -/
theorem weightedCylinderSum_comp_weightedCylinderSum (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k M o base r ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M o base r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp k M o base
    hbase r hr
  have hP := isIdempotentElem_noncommProd (plaquette k (C := C) M o base)
    (fun p => isIdempotentElem_plaquette k M o base hbase p) Finset.univ
    (fun p _ q _ _ => commute_plaquette k M o base p q)
  have hA' : ∀ y, weightedDualGraphMap k M o base r (weightedCylinderSum k M o base r y) =
      Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q) (weightedDualGraphMap k M o base r y) :=
    fun y => LinearMap.congr_fun hA y
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbase r hr0).1 ?_
  rw [LinearMap.comp_apply, hA', hA', ← Module.End.mul_apply, hP.eq]

end Cylinder

section Move

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbaseM : ∀ f, M.face (base f) = f) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
    base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The map of string-net spaces of the erasure of an edge carries a product of plaquette
operators of vertices of the old map to the product of the plaquette operators of the same
vertices of the new map. -/
theorem eraseEdgeNet_comp_list_prod_plaquette (L : List V') :
    eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ
        (L.map fun p' => plaquette k M o base (h.vertEquiv p')).prod =
      (L.map (plaquette k M' o' base')).prod ∘ₗ eraseEdgeNet k C h ho hd hd' hbase hbase' := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      comp_plaquette_eq_plaquette_comp k _ (h.vertEquiv a) a
        (eraseEdgeNet_comp_loops_loopAt k h ho hd hd' hbase hbase' a),
      LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

omit [CharZero k] [IsSpherical C] in
include hbaseM in
/-- **Erasing an edge and adding it again.** The state-sum operator of the erasure of an edge
between two different faces of a cell decomposition, followed by the operator of the addition
of that edge, is the identity of the state space. Here `r i` is a square root of the dimension
of the simple object `i`. -/
theorem weightedAddEdge_comp_weightedEraseEdge (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ
        weightedEraseEdge k h ho hd hd' hbase hbase' r = LinearMap.id := by
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbaseM r hr0).1
    ((bijective_eraseEdgeNet k C h ho hd hd' hbase hbase').1 ?_)
  exact (LinearMap.congr_fun
    (eraseEdgeNet_comp_weightedDualGraphMap_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr)
    (weightedEraseEdge k h ho hd hd' hbase hbase' r x)).trans
    (LinearMap.congr_fun (weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r)
        x)

include hbaseM in
/-- **The state sum of the erasure of an edge intertwines the state sums of the cylinders**
over the two cell decompositions. Here `r i` is a square root of the dimension of the simple
object `i`. -/
theorem weightedEraseEdge_comp_weightedCylinderSum (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M' o' base' r ∘ₗ weightedEraseEdge k h ho hd hd' hbase hbase' r := by
  classical
  have hfinV : Finite V' := Finite.of_surjective M'.vert M'.vert_surjective
  let _ : Fintype V' := Fintype.ofFinite V'
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base
    hbaseM r hr ((Finset.univ : Finset V').toList.map h.vertEquiv)
    ((Finset.nodup_toList _).map h.vertEquiv.injective)
    (fun p => List.mem_map.2 ⟨h.vertEquiv.symm p, Finset.mem_toList.2 (Finset.mem_univ _),
      h.vertEquiv.apply_symm_apply p⟩)
  have hA' := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M' o'
    base' hbase' r hr (Finset.univ : Finset V').toList (Finset.nodup_toList _)
    (fun p => Finset.mem_toList.2 (Finset.mem_univ p))
  have hG := weightedDualGraphMap_comp_weightedEraseEdge k h ho hd hd' hbase hbase' r
  have hτ := eraseEdgeNet_comp_list_prod_plaquette k (C := C) h ho hd hd' hbase hbase'
    (Finset.univ : Finset V').toList
  rw [List.map_map] at hA
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M' o' base' hbase' r hr0).1 ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  refine (LinearMap.congr_fun hG _).trans ?_
  rw [LinearMap.comp_apply]
  refine (congrArg (eraseEdgeNet k C h ho hd hd' hbase hbase')
    (LinearMap.congr_fun hA x)).trans ?_
  rw [LinearMap.comp_apply]
  refine (LinearMap.congr_fun hτ _).trans ?_
  rw [LinearMap.comp_apply]
  refine (congrArg ((Finset.univ : Finset V').toList.map (plaquette k M' o' base')).prod
    (LinearMap.congr_fun hG x).symm).trans ?_
  exact (LinearMap.congr_fun hA' _).symm

include hbaseM in
/-- **The state sum of the addition of an edge intertwines the state sums of the cylinders**
over the two cell decompositions. Here `r i` is a square root of the dimension of the simple
object `i`. -/
theorem weightedAddEdge_comp_weightedCylinderSum (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M' o' base' r =
      weightedCylinderSum k M o base r ∘ₗ weightedAddEdge k h ho hd hd' hbase hbase' r := by
  have hGH := weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr
  have hHG := weightedAddEdge_comp_weightedEraseEdge k h ho hbaseM hd hd' hbase hbase' r hr
  have hGA := weightedEraseEdge_comp_weightedCylinderSum k h ho hbaseM hd hd' hbase hbase' r hr
  calc weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M' o' base' r
      = weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ (weightedCylinderSum k M' o' base' r ∘ₗ
          weightedEraseEdge k h ho hd hd' hbase hbase' r) ∘ₗ
            weightedAddEdge k h ho hd hd' hbase hbase' r := by
        rw [LinearMap.comp_assoc, hGH, LinearMap.comp_id]
    _ = (weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ
          weightedEraseEdge k h ho hd hd' hbase hbase' r) ∘ₗ
            weightedCylinderSum k M o base r ∘ₗ
              weightedAddEdge k h ho hd hd' hbase hbase' r := by
        rw [← hGA, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = weightedCylinderSum k M o base r ∘ₗ weightedAddEdge k h ho hd hd' hbase hbase' r := by
        rw [hHG, LinearMap.id_comp]

include hbaseM in
/-- **The state sums of the two cylinders between a cell decomposition and the decomposition
without an edge compose to the state sum of the cylinder**: the state sum `G ∘ A` of the
cylinder from `M` to `M'`, followed by the state sum `H ∘ A'` of the cylinder from `M'` to `M`,
is the state sum `A` of the cylinder over `M`. Here `r i` is a square root of the dimension of
the simple object `i`. -/
theorem addEdge_comp_cylinder_comp_eraseEdge_comp_cylinder (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    (weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M' o' base' r) ∘ₗ
        weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M o base r := by
  have hGA : ∀ y, weightedEraseEdge k h ho hd hd' hbase hbase' r
      (weightedCylinderSum k M o base r y) = weightedCylinderSum k M' o' base' r
        (weightedEraseEdge k h ho hd hd' hbase hbase' r y) := fun y => LinearMap.congr_fun
    (weightedEraseEdge_comp_weightedCylinderSum k h ho hbaseM hd hd' hbase hbase' r hr) y
  have hHG : ∀ y, weightedAddEdge k h ho hd hd' hbase hbase' r
      (weightedEraseEdge k h ho hd hd' hbase hbase' r y) = y := fun y => LinearMap.congr_fun
    (weightedAddEdge_comp_weightedEraseEdge k h ho hbaseM hd hd' hbase hbase' r hr) y
  have hAA : ∀ y, weightedCylinderSum k M o base r (weightedCylinderSum k M o base r y) =
      weightedCylinderSum k M o base r y := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r hr) y
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [← hGA, hHG, hAA]

include hbaseM in
/-- **The state sums of the two cylinders between a cell decomposition and the decomposition
without an edge compose to the state sum of the cylinder**, in the other order: the state sum
`H ∘ A'` of the cylinder from `M'` to `M`, followed by the state sum `G ∘ A` of the cylinder
from `M` to `M'`, is the state sum `A'` of the cylinder over `M'`. Here `r i` is a square root
of the dimension of the simple object `i`. -/
theorem eraseEdge_comp_cylinder_comp_addEdge_comp_cylinder (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    (weightedEraseEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M o base r) ∘ₗ
        weightedAddEdge k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M' o' base' r =
      weightedCylinderSum k M' o' base' r := by
  have hHA : ∀ y, weightedAddEdge k h ho hd hd' hbase hbase' r
      (weightedCylinderSum k M' o' base' r y) = weightedCylinderSum k M o base r
        (weightedAddEdge k h ho hd hd' hbase hbase' r y) := fun y => LinearMap.congr_fun
    (weightedAddEdge_comp_weightedCylinderSum k h ho hbaseM hd hd' hbase hbase' r hr) y
  have hGH : ∀ y, weightedEraseEdge k h ho hd hd' hbase hbase' r
      (weightedAddEdge k h ho hd hd' hbase hbase' r y) = y := fun y => LinearMap.congr_fun
    (weightedEraseEdge_comp_weightedAddEdge k h ho hd hd' hbase hbase' r hr) y
  have hAA : ∀ y, weightedCylinderSum k M' o' base' r (weightedCylinderSum k M' o' base' r y) =
      weightedCylinderSum k M' o' base' r y := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M' o' base' hbase' r hr) y
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [← hHA, hGH, hAA]

end Move

end StringNet
