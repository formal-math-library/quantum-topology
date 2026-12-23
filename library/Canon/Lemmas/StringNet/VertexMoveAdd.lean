/-
Adding a vertex: the state sum with the cylinders over both decompositions.
-/
import Canon.Lemmas.StringNet.VertexMoveCylinder
import Canon.Lemmas.StringNet.VertexPassing

/-!
# Erasing a vertex and adding it again

Let `M'` be a cell decomposition `M` of a closed oriented surface with a vertex of valency two
erased, `A` and `A'` the state-sum operators of the cylinders over `M` and `M'`, and `G` and
`H` the operators of the cells of the erasure of the vertex and of its inverse. This file
proves that erasing the vertex and adding it again, between two cylinders over `M`, is the
cylinder over `M`: `A ∘ H ∘ G ∘ A = A`. In the string-net space the operator `H ∘ G` changes a
coloured graph by strands that run on the other side of the erased vertex, and the operator
`B_p` of that vertex, a factor of `A`, does not see the difference
(`StringNet.ker_eraseVertexNetOfCompatible_le_ker_plaquette`).

## Main statements

* `StringNet.weightedCylinderSum_comp_addVertex_comp_eraseVertex_comp_weightedCylinderSum`:
  `A ∘ H ∘ G ∘ A = A`.
* `StringNet.cylinder_comp_addVertex_comp_cylinder_comp_eraseVertex_comp_cylinder`:
  `(A ∘ H ∘ A') ∘ (G ∘ A) = A`.
* `StringNet.eraseVertex_comp_cylinder_comp_cylinder_comp_addVertex_comp_cylinder`:
  `(G ∘ A) ∘ (A ∘ H ∘ A') = A'`.
* `StringNet.cylinder_comp_addVertex_comp_cylinder_ne_zero`: `A ∘ H ∘ A'` is not zero when `A'`
  is not zero.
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

include hbaseM in
/-- **Erasing a vertex and adding it again, between two cylinders.** The operator of the
erasure of a vertex followed by the operator of the addition of the vertex, between two state
sums of the cylinder over the decomposition with the vertex, is the state sum of that cylinder:
`A ∘ H ∘ G ∘ A = A`. Here `r i` is a square root of the dimension of the simple object `i` and
`Dg` a square root of the sum of the squares of these dimensions. -/
theorem weightedCylinderSum_comp_addVertex_comp_eraseVertex_comp_weightedCylinderSum
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
        weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M o base r := by
  classical
  have hfinV : Finite V' := Finite.of_surjective M'.vert M'.vert_surjective
  let _ : Fintype V' := Fintype.ofFinite V'
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hD0 : Dg ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hD
    exact PivotalCategoryB.categoryDim_out_ne_zero k (C := C) hD.symm
  -- the vertices of the old map, the erased one last
  have hL : ((Finset.univ : Finset V').toList.map h.vertMap ++ [M.vert d]).Nodup := by
    refine List.Nodup.append ((Finset.nodup_toList _).map h.vertMap_injective)
      (List.nodup_singleton _) ?_
    intro p hp hq
    rw [List.mem_singleton] at hq
    obtain ⟨p', -, hp'⟩ := List.mem_map.1 hp
    have hr' : h.vertMap p' ∈ Set.range h.vertMap := ⟨p', rfl⟩
    rw [h.range_vertMap] at hr'
    exact hr' (hp'.trans hq)
  have hmem : ∀ p, p ∈ (Finset.univ : Finset V').toList.map h.vertMap ++ [M.vert d] :=
    fun p => by
      by_cases hp : p = M.vert d
      · exact List.mem_append_right _ (hp ▸ List.mem_singleton_self _)
      · have hp' : p ∈ Set.range h.vertMap := by
          rw [h.range_vertMap]
          exact hp
        obtain ⟨p', rfl⟩ := hp'
        exact List.mem_append_left _
          (List.mem_map.2 ⟨p', Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base
    hbaseM r hr _ hL hmem
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Module.End.mul_eq_comp] at hA
  have hG := weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg
  have hH := eraseVertexNetOfCompatible_comp_weightedDualGraphMap_comp_weightedAddVertex k h ho
      hbase hbase'
    r hr Dg hD
  have hAA := weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r hr
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M o base hbaseM r hr0).1 ?_
  -- the vector `s = A x` and its image under `H ∘ G` have the same image under `B_p ∘ π`
  set s := weightedCylinderSum k M o base r x with hs
  have h1 := LinearMap.congr_fun hG s
  have h2 := LinearMap.congr_fun hH (weightedEraseVertex k h ho hbase hbase' r Dg s)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2
  have hker : weightedDualGraphMap k M o base r (weightedAddVertex k h ho hbase hbase' r Dg
      (weightedEraseVertex k h ho hbase hbase' r Dg s)) - weightedDualGraphMap k M o base r s ∈
      LinearMap.ker (eraseVertexNetOfCompatible (C := C) k h ho hbase hbase') := by
    rw [LinearMap.mem_ker, map_sub, h2, h1, smul_smul, mul_inv_cancel₀ hD0, one_smul, sub_self]
  have hB := ker_eraseVertexNetOfCompatible_le_ker_plaquette k h ho hbase hbase' hker
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hB
  have h3 := LinearMap.congr_fun hA (weightedAddVertex k h ho hbase hbase' r Dg
    (weightedEraseVertex k h ho hbase hbase' r Dg s))
  have h4 := LinearMap.congr_fun hA s
  have h5 := LinearMap.congr_fun hAA x
  simp only [LinearMap.comp_apply] at h3 h4 h5
  simp only [LinearMap.comp_apply]
  rw [h3, hB, ← h4, h5]

include hbaseM in
/-- Erasing a vertex and adding it again: the state sum of the cylinder from a decomposition to
the decomposition with a vertex erased, followed by the state sum of the cylinder back with the
cylinder over the old decomposition on top, is the state sum of the cylinder over the old
decomposition: `(A ∘ H ∘ A') ∘ (G ∘ A) = A`. -/
theorem cylinder_comp_addVertex_comp_cylinder_comp_eraseVertex_comp_cylinder
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    (weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
        weightedCylinderSum k M' o' base' r) ∘ₗ
        weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M o base r := by
  have hGA := fun y => LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r hr Dg) y
  have hAA := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r hr) y
  have hkey := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_addVertex_comp_eraseVertex_comp_weightedCylinderSum k h ho hbaseM
      hbase hbase' r hr Dg hD) y
  simp only [LinearMap.comp_apply] at hGA hAA hkey
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [← hGA, hAA, hkey]

include hbaseM in
/-- Adding a vertex and erasing it again: the state sum of the cylinder from the decomposition
with a vertex erased to the old decomposition, with the cylinder over the old decomposition on
top, followed by the state sum of the cylinder back, is the state sum of the cylinder over the
decomposition with the vertex erased: `(G ∘ A) ∘ (A ∘ H ∘ A') = A'`. -/
theorem eraseVertex_comp_cylinder_comp_cylinder_comp_addVertex_comp_cylinder
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    (weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r) ∘ₗ
        weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
          weightedCylinderSum k M' o' base' r =
      weightedCylinderSum k M' o' base' r := by
  have hAA := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r hr) y
  have hkey := fun y => LinearMap.congr_fun
    (eraseVertex_comp_cylinder_comp_addVertex_comp_cylinder k h ho hbaseM hbase hbase' r hr Dg
      hD) y
  simp only [LinearMap.comp_apply] at hAA hkey
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [hAA, hkey]

include hbaseM in
/-- The state sum of the cylinder from the decomposition with a vertex erased to the old
decomposition, with the cylinder over the old decomposition on top, is not zero when the state
sum of the cylinder over the decomposition with the vertex erased is not zero. -/
theorem cylinder_comp_addVertex_comp_cylinder_ne_zero (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)
    (hA' : weightedCylinderSum k M' o' base' r ≠ 0) :
    weightedCylinderSum k M o base r ∘ₗ weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ
        weightedCylinderSum k M' o' base' r ≠ 0 := by
  intro h0
  have h1 := eraseVertex_comp_cylinder_comp_cylinder_comp_addVertex_comp_cylinder k h ho hbaseM
    hbase hbase' r hr Dg hD
  rw [h0, LinearMap.comp_zero] at h1
  exact hA' h1.symm

end StringNet
