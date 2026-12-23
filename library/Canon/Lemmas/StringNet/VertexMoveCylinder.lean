import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.VertexMoveWeights
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective

/-!
# Erasing a vertex: the state sums of the move and of the cylinders

Let `M'` be a cell decomposition `M` of a closed oriented surface with a vertex of valency two
erased, `A` and `A'` the state-sum operators of the cylinders over `M` and `M'`, and `G` and
`H` the operators of the cells of the erasure of the vertex and of its inverse. The state sum of
the cylinder from `M` to `M'` is `G ∘ A` and that of the cylinder from `M'` to `M` is `H ∘ A'`.
This file proves how these compose with the state sums of the cylinders, for a spherical fusion
category over an algebraically closed field of characteristic zero and square roots `r i` of
the dimensions of the simple objects, from the behaviour of the loops around the vertices under
the map `StringNet.eraseVertexNetOfCompatible` of string-net spaces
(`StringNet.eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap`,
`StringNet.eraseVertexNetOfCompatible_comp_loops_loopAt_vert`).

## Main statements

* `StringNet.weightedCylinderSum_neg`: the state-sum operator of a cylinder does not depend on the
  signs of the square roots.
* `StringNet.weightedEraseVertex_comp_weightedCylinderSum`: `G ∘ A = A' ∘ G`.
* `StringNet.weightedCylinderSum_comp_weightedEraseVertex_comp_weightedCylinderSum`:
  `A' ∘ (G ∘ A) = G ∘ A`.
* `StringNet.eraseVertex_comp_cylinder_comp_addVertex_comp_cylinder`:
  `(G ∘ A) ∘ (H ∘ A') = A'`.
* `StringNet.weightedEraseVertex_comp_weightedCylinderSum_ne_zero`: `G ∘ A` is not zero when
  `A'` is not zero.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

section Sign

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The state-sum operator of a cylinder does not change when the signs of all square roots of
the dimensions are changed: every edge carries two of them. -/
theorem weightedCylinderSum_neg (r : SimpleClass C → k) :
    weightedCylinderSum k M o base (-r) = weightedCylinderSum k M o base r := by
  unfold weightedCylinderSum
  simp only [Pi.neg_apply, neg_mul_neg]
  rfl

end Sign

section Move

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

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The map of string-net spaces of the erasure of a vertex carries a product of plaquette
operators of vertices of the old map, other than the erased one, to the product of the
plaquette operators of the same vertices of the new map. -/
theorem eraseVertexNetOfCompatible_comp_list_prod_plaquette (L : List V') :
    eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ
        (L.map fun p' => plaquette k (C := C) M o base (h.vertMap p')).prod =
      (L.map (plaquette k M' o' base')).prod ∘ₗ eraseVertexNetOfCompatible k h ho hbase hbase' := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      comp_plaquette_eq_plaquette_comp k _ (h.vertMap a) a
        (eraseVertexNetOfCompatible_comp_loops_loopAt_vertMap k h ho hbase hbase' a),
      LinearMap.comp_assoc, ih, LinearMap.comp_assoc]

include hbaseM in
/-- **The operator of the erasure of a vertex intertwines the state sums of the cylinders**
over the two cell decompositions: `G ∘ A = A' ∘ G`. Here `r i` is a square root of the
dimension of the simple object `i` and `Dg` is any weight of the erased vertex. -/
theorem weightedEraseVertex_comp_weightedCylinderSum (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) :
    weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r =
      weightedCylinderSum k M' o' base' r ∘ₗ weightedEraseVertex k h ho hbase hbase' r Dg := by
  classical
  have hfinV : Finite V' := Finite.of_surjective M'.vert M'.vert_surjective
  let _ : Fintype V' := Fintype.ofFinite V'
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hL : (M.vert d :: (Finset.univ : Finset V').toList.map h.vertMap).Nodup := by
    refine List.nodup_cons.2 ⟨fun hmem => ?_, (Finset.nodup_toList _).map h.vertMap_injective⟩
    obtain ⟨p', -, hp'⟩ := List.mem_map.1 hmem
    have hr' : h.vertMap p' ∈ Set.range h.vertMap := ⟨p', rfl⟩
    rw [h.range_vertMap] at hr'
    exact hr' hp'
  have hmem : ∀ p, p ∈ M.vert d :: (Finset.univ : Finset V').toList.map h.vertMap := fun p => by
    by_cases hp : p = M.vert d
    · exact hp ▸ List.mem_cons_self
    · have hp' : p ∈ Set.range h.vertMap := by
        rw [h.range_vertMap]
        exact hp
      obtain ⟨p', rfl⟩ := hp'
      exact List.mem_cons_of_mem _
        (List.mem_map.2 ⟨p', Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base
    hbaseM r hr _ hL hmem
  have hA' := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M' o'
    base' hbase' r hr (Finset.univ : Finset V').toList (Finset.nodup_toList _)
    (fun p => Finset.mem_toList.2 (Finset.mem_univ _))
  have hG := weightedDualGraphMap_comp_weightedEraseVertex k h ho hbase hbase' r hr Dg
  have hτ : eraseVertexNetOfCompatible k h ho hbase hbase' ∘ₗ
      ((M.vert d :: (Finset.univ : Finset V').toList.map h.vertMap).map
        (plaquette k (C := C) M o base)).prod =
      ((Finset.univ : Finset V').toList.map (plaquette k M' o' base')).prod ∘ₗ
        eraseVertexNetOfCompatible k h ho hbase hbase' := by
    rw [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      comp_plaquette_eq_self k _ (M.vert d)
        (eraseVertexNetOfCompatible_comp_loops_loopAt_vert k h ho hbase hbase' IsFusion.unit_end),
      List.map_map]
    exact eraseVertexNetOfCompatible_comp_list_prod_plaquette k h ho hbase hbase' _
  refine LinearMap.ext fun x => (bijective_weightedDualGraphMap k M' o' base' hbase' r hr0).1 ?_
  have h1 := LinearMap.congr_fun hG (weightedCylinderSum k M o base r x)
  have h2 := LinearMap.congr_fun hA x
  have h3 := LinearMap.congr_fun hA' (weightedEraseVertex k h ho hbase hbase' r Dg x)
  have h4 := LinearMap.congr_fun hG x
  have h5 := LinearMap.congr_fun hτ (weightedDualGraphMap k M o base r x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2 h3 h4 h5
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, h5, h3, h4, map_smul]

include hbaseM in
/-- The state sum of the cylinder from a cell decomposition to the decomposition with a vertex
erased is not changed by the state sum of the cylinder over the new decomposition:
`A' ∘ (G ∘ A) = G ∘ A`. -/
theorem weightedCylinderSum_comp_weightedEraseVertex_comp_weightedCylinderSum
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k) :
    weightedCylinderSum k M' o' base' r ∘ₗ weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ
        weightedCylinderSum k M o base r =
      weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r := by
  rw [← LinearMap.comp_assoc,
    ← weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r hr Dg,
    LinearMap.comp_assoc, weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r hr]

include hbaseM in
/-- **Adding a vertex and erasing it again.** The state sum of the cylinder from the
decomposition with the vertex erased to the old decomposition, followed by the state sum of the
cylinder back, is the state sum of the cylinder over the decomposition with the vertex erased:
`(G ∘ A) ∘ (H ∘ A') = A'`. Here `r i` is a square root of the dimension of the simple object
`i` and `Dg` a square root of the sum of the squares of these dimensions. -/
theorem eraseVertex_comp_cylinder_comp_addVertex_comp_cylinder (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    (weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r) ∘ₗ
        weightedAddVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M' o' base' r =
      weightedCylinderSum k M' o' base' r := by
  have hGA := fun y => LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedCylinderSum k h ho hbaseM hbase hbase' r hr Dg) y
  have hGH := fun y => LinearMap.congr_fun
    (weightedEraseVertex_comp_weightedAddVertex k h ho hbase hbase' r hr Dg hD) y
  have hAA := fun y => LinearMap.congr_fun
    (weightedCylinderSum_comp_weightedCylinderSum k M' o' base' hbase' r hr) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hGA hGH hAA
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  rw [hGA, hGH, hAA]

include hbaseM in
/-- The state sum of the cylinder from a cell decomposition to the decomposition with a vertex
erased is not zero when the state sum of the cylinder over the new decomposition is not
zero. -/
theorem weightedEraseVertex_comp_weightedCylinderSum_ne_zero (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)
    (hA' : weightedCylinderSum k M' o' base' r ≠ 0) :
    weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r ≠ 0 := by
  intro h0
  have h1 := eraseVertex_comp_cylinder_comp_addVertex_comp_cylinder k h ho hbaseM hbase hbase'
    r hr Dg hD
  rw [h0, LinearMap.zero_comp] at h1
  exact hA' h1.symm

end Move

end StringNet
