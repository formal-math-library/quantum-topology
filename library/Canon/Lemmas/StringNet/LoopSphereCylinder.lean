import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.LoopSphere
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The state sum of the cylinder over the loop on the sphere

The loop on the sphere is the cell decomposition of the sphere with one vertex, one edge and
two faces. A loop around its vertex bounds a disc, so the operator `B_p` of the vertex is the
identity of the string-net space of the sphere without the vertex, and the state-sum operator
of the cylinder is the identity of the state space.

## Main statements

* `StringNet.plaquette_loopSphere`: the operator of the vertex is the identity.
* `StringNet.weightedCylinderSum_loopSphere`: the state-sum operator of the cylinder is the
  identity.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- On the loop on the sphere the operator of the vertex is the identity: a loop around the
vertex is the dimension of its colour, and the dimensions are weighted so that their sum is
one. -/
theorem plaquette_loopSphere (p : Fin 1) :
    plaquette k (C := C) loopSphere loopSphereOrientation id p = LinearMap.id := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  have h1 : ∀ i : SimpleClass C, loops k (C := C) loopSphere loopSphereOrientation id
      (loopAt p i.out) = PivotalCategoryB.scalarDim k i.out • LinearMap.id := fun i => by
    rw [loops_loopSphere k (IsFusion.unit_end (k := k) (C := C)), loopAt,
      if_pos (Subsingleton.elim _ _)]
  have := Fintype.ofFinite (SimpleClass C)
  unfold plaquette
  unfold PivotalCategoryB.categoryDim at hD
  simp only [h1, smul_smul, ← sq]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_smul, smul_smul,
    ← finsum_eq_sum_of_fintype, inv_mul_cancel₀ hD, one_smul]

/-- On the loop on the sphere the state-sum operator of the cylinder is the identity, for
square roots `r i` of the dimensions of the simple objects. -/
theorem weightedCylinderSum_loopSphere (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k (C := C) loopSphere loopSphereOrientation id r = LinearMap.id := by
  have hr0 : ∀ i : SimpleClass C, r i ≠ 0 := fun i hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm
  have hbase : ∀ f, loopSphere.face ((id : Fin 2 → Fin 2) f) = f := by decide
  have hA := weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k (C := C)
    loopSphere loopSphereOrientation id hbase r hr [0] (List.nodup_singleton 0)
    (fun p => by rw [Subsingleton.elim p 0]; exact List.mem_singleton_self 0)
  rw [List.map_singleton, List.prod_singleton, plaquette_loopSphere, LinearMap.id_comp] at hA
  exact LinearMap.ext fun x =>
    (bijective_weightedDualGraphMap k loopSphere loopSphereOrientation id hbase r hr0).1
      (LinearMap.congr_fun hA x)

end StringNet
