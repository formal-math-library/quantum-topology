/-
The state sums of the cylinders between a cell decomposition and the decomposition without an
edge compose as the cylinders do.
-/
import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.StringNet.Weights
import Canon.StringNet.EdgeMove

/-!
# Erasing an edge: the state sums of the cylinders

Let `M'` be a cell decomposition `M` of a closed oriented surface with an edge between two
different faces erased, `A` and `A'` the state sums of the cylinders over `M` and `M'`
(`StringNet.cylinderStateSum`), and `f` and `f'` the state sums of the cylinders from `M` to
`M'` and from `M'` to `M` (`StringNet.eraseEdgeStateSum`, `StringNet.addEdgeStateSum`), for a
spherical fusion category over an algebraically closed field of characteristic zero.

## Main statements

* `StringNet.cylinderStateSum_comp_cylinderStateSum`: `A ∘ A = A` (Balsam and Kirillov,
  Theorem 4.4 (3)).
* `StringNet.eraseEdgeStateSum_comp_cylinderStateSum`,
  `StringNet.cylinderStateSum_comp_eraseEdgeStateSum`: `f ∘ A = f = A' ∘ f`, and likewise for
  `f'`: a cylinder glued to a cylinder is a cylinder.
* `StringNet.addEdgeStateSum_comp_eraseEdgeStateSum`,
  `StringNet.eraseEdgeStateSum_comp_addEdgeStateSum`: `f' ∘ f = A` and `f ∘ f' = A'`, so `f`
  and `f'` are inverse isomorphisms between the ranges of `A` and `A'`, the Turaev–Viro spaces
  of the two decompositions.
* `StringNet.weightedDualGraphMap_comp_eraseEdgeStateSum`: on string nets, `f` is the product of the
  plaquette operators followed by the map that reads a graph dual to `M` as a graph dual to
  `M'` (Kirillov, Lemma 5.2 and Lemma 5.4).
* `StringNet.bijOn_toClosed_comp_weightedDualGraphMap`: the map to the string-net space of the
  closed surface is bijective on the range of `A` (Kirillov, Theorem 5.1).
* `StringNet.eq_of_cylinderStateSum_comp_eq`: a linear map `g` into the state space with
  `A ∘ g = g` is determined by its composite with the map to the string-net space of the closed
  surface.
* `StringNet.eq_eraseEdgeStateSum_of_comp`, `StringNet.eq_addEdgeStateSum_of_comp`: `f` is the
  only linear map `g` with `A' ∘ g = g` and the same composite with the map to the string-net
  space of the closed surface, and likewise `f'`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Cylinder

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- **The state sum of the cylinder is a projector** (Balsam and Kirillov,
Theorem 4.4 (3)). -/
theorem cylinderStateSum_comp_cylinderStateSum
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    weightedCylinderSum k M o base r.1 ∘ₗ weightedCylinderSum k M o base r.1 =
      weightedCylinderSum k M o base r.1 :=
  weightedCylinderSum_comp_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)

include hbase in
/-- **The Turaev–Viro space of a cell decomposition is the string-net space of the closed
surface** (Kirillov, Theorem 5.1): the map from the state space to the string-net space of the
closed surface restricts to a bijection from the range of the state sum of the cylinder. -/
theorem bijOn_toClosed_comp_weightedDualGraphMap
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Set.BijOn (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1)
      (LinearMap.range (weightedCylinderSum k M o base r.1)) Set.univ := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hπ := bijective_weightedDualGraphMap k M o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have hG := map_range_weightedCylinderSum k M o base hbase r.1 hr
  have hT := bijective_toClosed_comp_subtype_plaquette k C M o base hbase
  have hmem : ∀ x ∈ LinearMap.range (weightedCylinderSum k M o base r.1),
      weightedDualGraphMap k M o base r.1 x ∈ ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p -
          1) :=
    fun x hx => hG ▸ Submodule.mem_map_of_mem hx
  refine ⟨fun _ _ => Set.mem_univ _, fun x hx y hy hxy => ?_, fun z _ => ?_⟩
  · exact hπ.1 (congrArg Subtype.val
      (hT.1 (a₁ := ⟨_, hmem x hx⟩) (a₂ := ⟨_, hmem y hy⟩) hxy))
  · obtain ⟨⟨w, hw⟩, rfl⟩ := hT.2 z
    rw [← hG] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨x, hx, rfl⟩

include hbase in
/-- A linear map into the state space that the state sum of the cylinder does not change is
determined by its composite with the map to the string-net space of the closed surface. -/
theorem eq_of_cylinderStateSum_comp_eq {W : Type*} [AddCommGroup W] [Module k W]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (f g : W →ₗ[k] labelSumSpace k C M o base)
    (hf : weightedCylinderSum k M o base r.1 ∘ₗ f = f)
    (hg : weightedCylinderSum k M o base r.1 ∘ₗ g = g)
    (h : (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ f =
      (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ g) : f = g :=
  LinearMap.ext fun x => (bijOn_toClosed_comp_weightedDualGraphMap k M o base hbase r).2.1
    ⟨f x, LinearMap.congr_fun hf x⟩ ⟨g x, LinearMap.congr_fun hg x⟩ (LinearMap.congr_fun h x)

end Cylinder

section Move

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
  (hbaseM : ∀ f, M.face (base f) = f) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
    base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

include hbaseM in
/-- The state sum of the cylinder over a cell decomposition, followed by the state sum of the
cylinder to the decomposition without an edge, is the latter. -/
theorem eraseEdgeStateSum_comp_cylinderStateSum :
    eraseEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M o base r.1 =
      eraseEdgeStateSum k h ho hd hd' hbase hbase' r := by
  rw [eraseEdgeStateSum, cylinderStateSum, LinearMap.comp_assoc,
    cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩]

include hbaseM in
/-- The state sum of the cylinder from a cell decomposition to the decomposition without an
edge, followed by the state sum of the cylinder over the latter, is the former. -/
theorem cylinderStateSum_comp_eraseEdgeStateSum :
    weightedCylinderSum k M' o' base' r.1 ∘ₗ eraseEdgeStateSum k h ho hd hd' hbase hbase' r =
      eraseEdgeStateSum k h ho hd hd' hbase hbase' r := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hGA := weightedEraseEdge_comp_weightedCylinderSum k h ho hbaseM hd hd' hbase hbase' r.1 hr
  have hAA := weightedCylinderSum_comp_weightedCylinderSum k M o base hbaseM r.1 hr
  unfold eraseEdgeStateSum cylinderStateSum
  rw [← LinearMap.comp_assoc, ← hGA, LinearMap.comp_assoc, hAA]

/-- The state sum of the cylinder over a cell decomposition without an edge, followed by the
state sum of the cylinder to the decomposition with the edge, is the latter. -/
theorem addEdgeStateSum_comp_cylinderStateSum :
    addEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ weightedCylinderSum k M' o' base' r.1 =
      addEdgeStateSum k h ho hd hd' hbase hbase' r := by
  rw [addEdgeStateSum, cylinderStateSum, LinearMap.comp_assoc,
    cylinderStateSum_comp_cylinderStateSum k M' o' base' hbase' ⟨r.1, r.2.1⟩]

include hbaseM in
/-- The state sum of the cylinder from a cell decomposition without an edge to the
decomposition with the edge, followed by the state sum of the cylinder over the latter, is the
former. -/
theorem cylinderStateSum_comp_addEdgeStateSum :
    weightedCylinderSum k M o base r.1 ∘ₗ addEdgeStateSum k h ho hd hd' hbase hbase' r =
      addEdgeStateSum k h ho hd hd' hbase hbase' r := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have hHA := weightedAddEdge_comp_weightedCylinderSum k h ho hbaseM hd hd' hbase hbase' r.1 hr
  have hAA := weightedCylinderSum_comp_weightedCylinderSum k M' o' base' hbase' r.1 hr
  unfold addEdgeStateSum cylinderStateSum
  rw [← LinearMap.comp_assoc, ← hHA, LinearMap.comp_assoc, hAA]

include hbaseM in
/-- **The state sums of the two cylinders between a cell decomposition and the decomposition
without an edge compose to the state sum of the cylinder over the first**: going from `M` to
`M'` and back is the cylinder over `M`. -/
theorem addEdgeStateSum_comp_eraseEdgeStateSum :
    addEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ
        eraseEdgeStateSum k h ho hd hd' hbase hbase' r = weightedCylinderSum k M o base r.1 :=
  addEdge_comp_cylinder_comp_eraseEdge_comp_cylinder k h ho hbaseM hd hd' hbase hbase' r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

include hbaseM in
/-- **The state sums of the two cylinders between a cell decomposition and the decomposition
without an edge compose to the state sum of the cylinder over the second**: going from `M'` to
`M` and back is the cylinder over `M'`. -/
theorem eraseEdgeStateSum_comp_addEdgeStateSum :
    eraseEdgeStateSum k h ho hd hd' hbase hbase' r ∘ₗ
        addEdgeStateSum k h ho hd hd' hbase hbase' r = weightedCylinderSum k M' o' base' r.1 :=
  eraseEdge_comp_cylinder_comp_addEdge_comp_cylinder k h ho hbaseM hd hd' hbase hbase' r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)

include hbaseM in
/-- **The state sum of the cylinder to the decomposition without an edge, on string nets**
(Kirillov, Lemma 5.2 and Lemma 5.4): the state sum from `M` to `M'`, followed by the map from
the state space of `M'` to its string-net space, is the map from the state space of `M` to its
string-net space, followed by the product of the plaquette operators of all vertices and by
the map that reads a graph dual to `M` as a graph dual to `M'`. -/
theorem weightedDualGraphMap_comp_eraseEdgeStateSum (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L)
    : weightedDualGraphMap k M' o' base' r.1 ∘ₗ eraseEdgeStateSum k h ho hd hd' hbase hbase' r =
      eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ
        (L.map (plaquette k M o base)).prod ∘ₗ weightedDualGraphMap k M o base r.1 := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out :=
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  unfold eraseEdgeStateSum cylinderStateSum
  rw [← LinearMap.comp_assoc, weightedDualGraphMap_comp_weightedEraseEdge, LinearMap.comp_assoc,
    weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base hbaseM r.1
      hr L hL hmem]

include hbaseM in
/-- **The state sum of the cylinder to the decomposition without an edge is determined by its
properties**: a linear map that the cylinder over `M'` glued on top does not change, and that
has the same composite with the map to the string-net space of the closed surface, is the
state sum. So the cell decomposition of the cylinder used for the state sum plays no role. -/
theorem eq_eraseEdgeStateSum_of_comp
    (g : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M' o' base')
    (hg : weightedCylinderSum k M' o' base' r.1 ∘ₗ g = g)
    (hρ : (toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r.1) ∘ₗ g =
      (toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r.1) ∘ₗ
        eraseEdgeStateSum k h ho hd hd' hbase hbase' r) :
    g = eraseEdgeStateSum k h ho hd hd' hbase hbase' r :=
  eq_of_cylinderStateSum_comp_eq k M' o' base' hbase' ⟨r.1, r.2.1⟩ _ _ hg
    (cylinderStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) hρ

include hbaseM in
/-- **The state sum of the cylinder to the decomposition with the edge is determined by its
properties**: a linear map that the cylinder over `M` glued on top does not change, and that
has the same composite with the map to the string-net space of the closed surface, is the
state sum. -/
theorem eq_addEdgeStateSum_of_comp
    (g : labelSumSpace k C M' o' base' →ₗ[k] labelSumSpace k C M o base)
    (hg : weightedCylinderSum k M o base r.1 ∘ₗ g = g)
    (hρ : (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ g =
      (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) ∘ₗ
        addEdgeStateSum k h ho hd hd' hbase hbase' r) :
    g = addEdgeStateSum k h ho hd hd' hbase hbase' r :=
  eq_of_cylinderStateSum_comp_eq k M o base hbaseM ⟨r.1, r.2.1⟩ _ _ hg
    (cylinderStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r) hρ

end Move

end StringNet
