import Canon.Lemmas.StringNet.ExtendedLabelSum
import Canon.Lemmas.StringNet.ExtendedPlaquetteAlgebra
import Canon.Lemmas.StringNet.ExtendedStateSumLoops
import Canon.StringNet.ExtendedTuraevViroSpace

/-!
# The cylinder operator of an extended surface in the string-net space

The map from the state space of a cell decomposition of an extended surface, with the embedded
discs coloured by the duals of the boundary values, to the string-net space of the surface
without the vertices (`StringNet.extendedWeightedDualGraphMap`) sends a vector with the
labelling `l` to the string net that it colours, times the product of the weights of the
labels. This file shows that, for weights that are square roots of the dimensions, it carries
the cylinder operator of the extended surface to the product of the operators `B_p` of all
vertices, and that the image of the extended Turaev–Viro space, the range of the cylinder
operator, is the space of the string nets fixed by every `B_p`.

## Main statements

* `StringNet.extendedWeightedDualGraphMap_comp_cylinderOperator`: the cylinder
  operator adds a loop around every vertex.
* `StringNet.extendedWeightedDualGraphMap_comp_cylinderOperator_eq_list_prod`,
  `StringNet.extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd`: the
  cylinder operator is carried to the product of the operators `B_p`.
* `StringNet.map_extendedTuraevViroSpace`: the image of the extended Turaev–Viro space is the
  space of the vectors fixed by every operator `B_p`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Cylinder

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (DrinfeldCenter C))

/-- **The cylinder operator of an extended surface adds loops around the vertices.** Let `r i`
be a square root of the dimension of the simple object `i`. The map from the state space of
the extended surface whose discs are coloured by the duals of the boundary values `Y` to the
string-net space of the surface without the vertices, after the cylinder operator, is the sum,
over the colourings `κ` of the vertices by classes of simple objects, of the operators that add
a loop coloured `κ v` around every vertex `v`, weighted by the product of the dimensions of the
`κ v` and by the inverse of the sum of the squares of the dimensions for every vertex, after
the map from the state space. -/
theorem extendedWeightedDualGraphMap_comp_cylinderOperator
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ
        TuraevViro.cylinderOperator k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          (extendedLoops k M o base.1 Y (fun v => (κ v).out) ∘ₗ
            extendedWeightedDualGraphMap k M o base Y r.1) :=
  comp_cylinderOperator_eq_finsum_smul_extendedLoops_comp k M o base Y r
    (extendedWeightedDualGraphMap k M o base Y r.1)
    fun l x => extendedWeightedDualGraphMap_discLabelIncl k M o base Y r.1 l x

/-- **The cylinder operator of an extended surface is the product of the operators `B_p`**,
the product being taken along a list of all vertices without repetitions: the map from the
state space of the extended surface whose discs are coloured by the duals of the boundary
values to the string-net space of the surface without the vertices carries the cylinder
operator to the product of the operators `B_p` of all vertices. -/
theorem extendedWeightedDualGraphMap_comp_cylinderOperator_eq_list_prod
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ
        TuraevViro.cylinderOperator k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      (L.map (extendedPlaquette k M o base.1 Y)).prod ∘ₗ
        extendedWeightedDualGraphMap k M o base Y r.1 := by
  classical
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [extendedWeightedDualGraphMap_comp_cylinderOperator k M o base Y r,
    list_prod_extendedPlaquette k M o base.1 Y L hL hmem]
  refine LinearMap.ext fun x => ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

/-- **The cylinder operator of an extended surface is the product of the operators `B_p`**,
the product being taken over all vertices in any order. -/
theorem extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd
    [Fintype V] [DecidableEq V]
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    extendedWeightedDualGraphMap k M o base Y r.1 ∘ₗ
        TuraevViro.cylinderOperator k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r =
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 Y)
          (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 Y p q) ∘ₗ
        extendedWeightedDualGraphMap k M o base Y r.1 := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [extendedWeightedDualGraphMap_comp_cylinderOperator k M o base Y r,
    noncommProd_extendedPlaquette k M o base.1 Y]
  refine LinearMap.ext fun x => ?_
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

/-- **The extended Turaev–Viro space is the space of the string nets fixed by the operators
`B_p`.** The image, under the map from the state space of the extended surface whose discs are
coloured by the duals of the boundary values to the string-net space of the surface without the
vertices, of the range of the cylinder operator is the space of the vectors fixed by the
operator `B_p` of every vertex `p`. -/
theorem map_extendedTuraevViroSpace
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    (extendedTuraevViroSpace k M o base (fun f => (Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) r).map
        (extendedWeightedDualGraphMap k M o base Y r.1) =
      ⨅ p, LinearMap.ker (extendedPlaquette k (C := C) M o base.1 Y p - 1) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  rw [extendedTuraevViroSpace, ← LinearMap.range_comp,
    extendedWeightedDualGraphMap_comp_cylinderOperator_eq_noncommProd k M o base Y r,
    LinearMap.range_comp,
    LinearMap.range_eq_top.2 (bijective_extendedWeightedDualGraphMap k M o base Y r.1 hr0).2,
    Submodule.map_top, range_noncommProd_extendedPlaquette k M o base.1 Y base.2]

end Cylinder

end StringNet
