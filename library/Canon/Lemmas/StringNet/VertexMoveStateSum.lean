/-
The state sums of the cylinders between a cell decomposition and the decomposition without a
vertex of valency two compose as the cylinders do.
-/
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.VertexMoveAdd
import Canon.StringNet.VertexMove

/-!
# Erasing a vertex: the state sums of the cylinders

Let `M'` be a cell decomposition `M` of a closed oriented surface with a vertex of valency two
erased, `A` and `A'` the state sums of the cylinders over `M` and `M'`
(`StringNet.cylinderStateSum`), and `f` and `f'` the state sums of the cylinders from `M` to
`M'` and from `M'` to `M` (`StringNet.eraseVertexStateSum`, `StringNet.addVertexStateSum`), for
a spherical fusion category over an algebraically closed field of characteristic zero.

## Main statements

* `StringNet.eraseVertexStateSum_eq_weightedEraseVertex_comp`: `f = G ∘ A`, with `G` the operator
  of the cells of the erasure: one of the two product layers is enough.
* `StringNet.eraseVertexStateSum_comp_cylinderStateSum`,
  `StringNet.cylinderStateSum_comp_eraseVertexStateSum`: `f ∘ A = f = A' ∘ f`, and likewise
  `StringNet.addVertexStateSum_comp_cylinderStateSum`,
  `StringNet.cylinderStateSum_comp_addVertexStateSum` for `f'`: a cylinder glued to a cylinder
  is a cylinder.
* `StringNet.addVertexStateSum_comp_eraseVertexStateSum`,
  `StringNet.eraseVertexStateSum_comp_addVertexStateSum`: `f' ∘ f = A` and `f ∘ f' = A'`, so
  `f` and `f'` are inverse isomorphisms between the ranges of `A` and `A'`, the Turaev–Viro
  spaces of the two decompositions.
* `StringNet.weightedDualGraphMap_comp_eraseVertexStateSum`,
  `StringNet.eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_addVertexStateSum`: the two
      state
  sums on string nets, in terms of the map that fills in the erased vertex.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbaseM : ∀ f, M.face (base f) = f)
  (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

include hbaseM in
/-- The product layer over the new decomposition may be left out of the state sum of the
erasure of a vertex: the three layers give `A' ∘ G ∘ A = G ∘ A`. -/
theorem eraseVertexStateSum_eq_weightedEraseVertex_comp :
    eraseVertexStateSum k h ho hbase hbase' r Dg =
      weightedEraseVertex k h ho hbase hbase' r.1 Dg.1 ∘ₗ weightedCylinderSum k M o base r.1 :=
  weightedCylinderSum_comp_weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase'
    r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1

include hbaseM in
/-- The state sum of the cylinder from a decomposition to the decomposition with a vertex
erased absorbs the state sum of the cylinder over the decomposition where it starts:
`f ∘ A = f`. -/
theorem eraseVertexStateSum_comp_cylinderStateSum :
    eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r.1 =
      eraseVertexStateSum k h ho hbase hbase' r Dg := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg,
    LinearMap.comp_assoc, cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩]

include hbaseM in
/-- The state sum of the cylinder from a decomposition to the decomposition with a vertex
erased is not changed by the state sum of the cylinder over the new decomposition:
`A' ∘ f = f`. -/
theorem cylinderStateSum_comp_eraseVertexStateSum :
    weightedCylinderSum k M' o' base' r.1 ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      eraseVertexStateSum k h ho hbase hbase' r Dg := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg,
    weightedCylinderSum_comp_weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase
      hbase' r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1]

/-- The state sum of the cylinder from a decomposition to a decomposition with one more vertex
absorbs the state sum of the cylinder over the decomposition where it starts: `f' ∘ A' = f'`. -/
theorem addVertexStateSum_comp_cylinderStateSum :
    addVertexStateSum k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M' o' base' r.1 =
      addVertexStateSum k h ho hbase hbase' r Dg := by
  unfold addVertexStateSum cylinderStateSum
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc,
    cylinderStateSum_comp_cylinderStateSum k M' o' base' hbase' ⟨r.1, r.2.1⟩]

include hbaseM in
/-- The state sum of the cylinder from a decomposition to a decomposition with one more vertex
is not changed by the state sum of the cylinder over the new decomposition: `A ∘ f' = f'`. -/
theorem cylinderStateSum_comp_addVertexStateSum :
    weightedCylinderSum k M o base r.1 ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
      addVertexStateSum k h ho hbase hbase' r Dg := by
  unfold addVertexStateSum cylinderStateSum
  rw [← LinearMap.comp_assoc,
    cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩]

include hbaseM in
/-- **Erasing a vertex and adding it again**: the state sum of the cylinder from a
decomposition to the decomposition with a vertex erased, followed by the state sum of the
cylinder back, is the state sum of the cylinder over the old decomposition: `f' ∘ f = A`. -/
theorem addVertexStateSum_comp_eraseVertexStateSum :
    addVertexStateSum k h ho hbase hbase' r Dg ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      weightedCylinderSum k M o base r.1 := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg]
  exact cylinder_comp_addVertex_comp_cylinder_comp_eraseVertex_comp_cylinder k h ho hbaseM hbase
    hbase' r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
    (sq_eq_finsum_scalarDim_sq k Dg.2)

include hbaseM in
/-- **Adding a vertex and erasing it again**: the state sum of the cylinder from the
decomposition with a vertex erased to the old decomposition, followed by the state sum of the
cylinder back, is the state sum of the cylinder over the decomposition with the vertex erased:
`f ∘ f' = A'`. -/
theorem eraseVertexStateSum_comp_addVertexStateSum :
    eraseVertexStateSum k h ho hbase hbase' r Dg ∘ₗ addVertexStateSum k h ho hbase hbase' r Dg =
      weightedCylinderSum k M' o' base' r.1 := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg]
  exact eraseVertex_comp_cylinder_comp_cylinder_comp_addVertex_comp_cylinder k h ho hbaseM hbase
    hbase' r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
    (sq_eq_finsum_scalarDim_sq k Dg.2)

/-- On string nets, the state sum of the cylinder from a decomposition to the decomposition
with a vertex erased is `Dg⁻¹` times the map that fills in the erased vertex, after the state
sum of the cylinder over the old decomposition. -/
theorem weightedDualGraphMap_comp_eraseVertexStateSum :
    weightedDualGraphMap k M' o' base' r.1 ∘ₗ eraseVertexStateSum k h ho hbase hbase' r Dg =
      Dg.1⁻¹ • eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ
        weightedDualGraphMap k M o base r.1 ∘ₗ
        weightedCylinderSum k M o base r.1 := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho
    (face_base_of_compatible h hbase hbase') hbase hbase' r Dg, ← LinearMap.comp_assoc,
    weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r.1
      (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1, LinearMap.smul_comp,
    LinearMap.comp_assoc]

include hbaseM in
/-- On string nets, the state sum of the cylinder from a decomposition to a decomposition with
one more vertex, followed by the map that fills in the new vertex, is `Dg` times the state sum
of the cylinder over the decomposition where it starts. -/
theorem eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_addVertexStateSum :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ weightedDualGraphMap k M o base r.1 ∘ₗ
        addVertexStateSum k h ho hbase hbase' r Dg =
      Dg.1 • weightedDualGraphMap k M' o' base' r.1 ∘ₗ weightedCylinderSum k M' o' base' r.1 := by
  have hD := sq_eq_finsum_scalarDim_sq k Dg.2
  have hD0 : Dg.1 ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero k (C := C) hD.symm
  have hG := weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r.1
    (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
  have hff := eraseVertexStateSum_comp_addVertexStateSum k h ho hbaseM hbase hbase' r Dg
  have hAf := cylinderStateSum_comp_addVertexStateSum k h ho hbaseM hbase hbase' r Dg
  refine LinearMap.ext fun x => ?_
  have h1 := LinearMap.congr_fun hG (addVertexStateSum k h ho hbase hbase' r Dg x)
  have h2 := LinearMap.congr_fun hff x
  have h3 := LinearMap.congr_fun hAf x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply,
    eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho hbaseM hbase hbase' r Dg] at h1 h2 h3
  rw [h3] at h2
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [← h2, h1, smul_smul, mul_inv_cancel₀ hD0, one_smul]

end StringNet
