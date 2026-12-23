/-
The state-sum operator of a cylinder adds a loop around every vertex.
-/
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.StateSumLoops
import Canon.StringNet.Cylinder

/-!
# The state-sum operator of a cylinder in the string-net space

The map from the state space of a cell decomposition to the string-net space of the surface
without the vertices sends a vector with the labelling `l` to the dual graph coloured by it,
times the product of the square roots of the dimensions of the labels.  This file shows that it
carries the state-sum operator of the cylinder to the operator that adds a loop around every
vertex, coloured by the sum of the simple objects weighted by their dimensions and divided by
the sum of the squares of the dimensions
(`StringNet.weightedDualGraphMap_comp_weightedCylinderSum`): the sum over the labellings of the
top edges and over the dual bases of the vertical 2-cells is the completeness relation on every
strand of the graph with the loops.

## Main statements

* `StringNet.weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp`,
  `StringNet.weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp`: the map
  carries the state-sum operator of the cylinder to the product of the plaquette operators of all
  vertices.
* `StringNet.toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum`: the state-sum operator of
  the cylinder does not change the class in the string-net space of the closed surface.
* `StringNet.map_range_weightedCylinderSum`: the image of the range of the state-sum operator of
  the cylinder is the space of the vectors fixed by every plaquette operator.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)

include hbase in
/-- **The state-sum operator of the cylinder adds loops around the vertices.**  Let `r i` be a
square root of the dimension of the simple object `i`.  The map from the state space to the
string-net space of the surface without the vertices, after the state-sum operator of the
cylinder, is the sum, over the colourings `κ` of the vertices by classes of simple objects, of
the operators that add a loop coloured `κ v` around every vertex `v`, weighted by the product
of the dimensions of the `κ v` and by the inverse of the sum of the squares of the dimensions
for every vertex, after the map from the state space. -/
theorem weightedDualGraphMap_comp_weightedCylinderSum (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedDualGraphMap k M o base r ∘ₗ weightedCylinderSum k M o base r =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          (loops k M o base (fun v => (κ v).out) ∘ₗ weightedDualGraphMap k M o base r) := by
  classical
  obtain ⟨T, hT, hTl⟩ : ∃ T : labelSumSpace k C M o base →ₗ[k] labelSumSpace k C M o base,
      weightedCylinderSum k M o base r =
        (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V • T ∧
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        T (labelIncl k C M o base l x) =
          (∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
            ((∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) * ∏ᶠ e, r (l e) * r (l' e)) •
              (labelIncl k C M o base l' ∘ₗ
                project k M o base (loopColour o (fun v => (κ v).out) fun e => (l e).out)
                  (fun e => (l' e).out) ∘ₗ
                loopsTensor k M o base (fun v => (κ v).out) fun e => (l e).out)) x :=
    ⟨_, rfl, fun l x => DirectSum.toModule_lof (M := fun l : E → SimpleClass C =>
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) k l x⟩
  rw [hT, LinearMap.comp_smul,
    weightedDualGraphMap_comp_eq_finsum_smul_loops_comp k M o base hbase r r r
      (fun i => by rw [← hr, sq]) _ T hTl]

include hbase in
/-- **The state-sum operator of the cylinder is the product of the plaquette operators.**  Let
`r i` be a square root of the dimension of the simple object `i`.  The map from the state space
to the string-net space of the surface without the vertices carries the state-sum operator of
the cylinder to the product of the plaquette operators of all vertices. -/
theorem weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp [IsSpherical C]
    [CharZero k] [Fintype V] [DecidableEq V] (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedDualGraphMap k M o base r ∘ₗ weightedCylinderSum k M o base r =
      Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q) ∘ₗ weightedDualGraphMap k M o base r :=
            by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r hr,
    noncommProd_plaquette k M o base]
  refine LinearMap.ext fun x => ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

include hbase in
/-- **The state-sum operator of the cylinder is the product of the plaquette operators**, the
product being taken along a list of all vertices without repetitions. -/
theorem weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp [IsSpherical C]
    [CharZero k] (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    weightedDualGraphMap k M o base r ∘ₗ weightedCylinderSum k M o base r =
      (L.map (plaquette k (C := C) M o base)).prod ∘ₗ weightedDualGraphMap k M o base r := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r hr,
    list_prod_plaquette k M o base L hL hmem]
  refine LinearMap.ext fun x => ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

include hbase in
/-- **The state-sum operator of the cylinder does not change the class in the string-net space
of the closed surface.**  Let `r i` be a square root of the dimension of the simple object `i`.
The map from the state space to the string-net space of the closed surface is not changed by
the state-sum operator of the cylinder. -/
theorem toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum [IsSpherical C] [CharZero k]
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r ∘ₗ weightedCylinderSum k M o base r =
      toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp k M o base hbase r
      hr]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  refine ((Submodule.Quotient.eq _).2 ?_).symm
  exact sub_noncommProd_apply_mem (plaquette k (C := C) M o base) _ Finset.univ _
    (fun p _ y => loopRelations_le_crossRelations k C M o base IsFusion.unit_end hbase
      (sub_plaquette_apply_mem k M o base p y)) (weightedDualGraphMap k M o base r x)

include hbase in
/-- **The space of ground states is the image of the range of the state-sum operator of the
cylinder.**  Let `r i` be a square root of the dimension of the simple object `i`.  The image,
under the map from the state space to the string-net space of the surface without the vertices,
of the range of the state-sum operator of the cylinder is the space of the vectors fixed by
every plaquette operator. -/
theorem map_range_weightedCylinderSum [IsSpherical C] [CharZero k] (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    (LinearMap.range (weightedCylinderSum k M o base r)).map (weightedDualGraphMap k M o base r) =
      ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  rw [← LinearMap.range_comp,
    weightedDualGraphMap_comp_weightedCylinderSum_eq_noncommProd_plaquette_comp k M o base hbase r
        hr,
    LinearMap.range_comp,
    LinearMap.range_eq_top.2 (bijective_weightedDualGraphMap k M o base hbase r hr0).2,
    Submodule.map_top, range_noncommProd_plaquette k M o base hbase]

end Cylinder

end StringNet
