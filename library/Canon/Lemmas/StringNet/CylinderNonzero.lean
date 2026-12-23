/-
The state-sum operator of a cylinder is not zero on the small cell decompositions of the sphere.
-/
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.LoopSphere
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.StringNet.VertexNetLoop
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# The state-sum operator of a cylinder is not zero

For a spherical fusion category over an algebraically closed field of characteristic zero, the
state-sum operator `A` of the cylinder over a cell decomposition satisfies
`toClosed ∘ π ∘ A = toClosed ∘ π`, and `π` maps its range onto a copy of the string-net space of
the closed surface. So `A` is not zero exactly when the string-net space of the closed surface
is not zero. This file shows that this is the case for the cell decomposition of the sphere
with one vertex and a loop.

## Main statements

* `StringNet.nontrivial_stateSpace`: the state space of a cell decomposition is not zero.
* `StringNet.weightedCylinderSum_ne_zero_iff`: the state-sum operator of the cylinder is not zero
  exactly when the string-net space of the closed surface is not zero.
* `StringNet.loopRelations_loopSphere_eq_bot`: on the sphere with one vertex and a loop there are no
  relations to impose, as a loop around the vertex is already the dimension of its colour.
* `StringNet.weightedCylinderSum_loopSphere_ne_zero`: the state-sum operator of the cylinder
  over this decomposition of the sphere is not zero.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct

section General

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] in
/-- The state space of a cell decomposition is not zero: the summand of the labelling of all
edges by the unit object contains a tensor product of nonzero vertex colours. -/
theorem nontrivial_stateSpace (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : F → D) : Nontrivial (labelSumSpace k C M o base) := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  choose ψ hψ using exists_hom_boundaryWord_ne_zero M o base h1
    (fun _ : E => (SimpleClass.unit k C).out) (fun _ => ⟨e1⟩)
  refine nontrivial_of_ne (labelIncl k C M o base (fun _ => SimpleClass.unit k C)
    (PiTensorProduct.tprod k ψ)) 0 fun h0 => ?_
  exact PiTensorProduct.tprod_ne_zero hψ
    (labelIncl_injective _ (h0.trans (map_zero _).symm))

omit [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The square roots of the dimensions of the simple objects are not zero. -/
theorem ne_zero_of_sq_eq_scalarDim (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (i : SimpleClass C) : r i ≠ 0 :=
  fun hri => by
    have h := hr i
    rw [hri, zero_pow two_ne_zero] at h
    exact scalarDim_ne_zero_of_simple k ‹_› i.out h.symm

/-- **The state-sum operator of the cylinder is not zero exactly when the string-net space of
the closed surface is not zero.** -/
theorem weightedCylinderSum_ne_zero_iff (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : F → D) (hbase : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k M o base r ≠ 0 ↔ Nontrivial (closedSpace k C M o base) := by
  have hπ := bijective_weightedDualGraphMap k M o base hbase r (ne_zero_of_sq_eq_scalarDim k r hr)
  have hA := toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r hr
  constructor
  · intro hne
    by_contra htriv
    rw [not_nontrivial_iff_subsingleton] at htriv
    have htriv' : Subsingleton (space k C M o base ⧸ loopRelations k C M o base) := by
      rw [← crossRelations_eq_loopRelations k C M o base hbase]
      exact htriv
    have hmap := map_range_weightedCylinderSum k M o base hbase r hr
    have hbij := bijective_mkQ_comp_subtype_plaquette k (C := C) M o base hbase
    refine hne (LinearMap.ext fun x => hπ.1 ?_)
    have hx : weightedDualGraphMap k M o base r (weightedCylinderSum k M o base r x) ∈
        ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)
    have h0 := hbij.1 (a₁ := ⟨_, hx⟩) (a₂ := 0) (htriv'.elim _ _)
    rw [LinearMap.zero_apply, map_zero]
    exact congrArg Subtype.val h0
  · intro hnt h0
    rw [h0, LinearMap.comp_zero, LinearMap.comp_zero] at hA
    obtain ⟨y, hy⟩ := exists_ne (0 : closedSpace k C M o base)
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (crossRelations k C M o base) y
    obtain ⟨z, rfl⟩ := hπ.2 x
    exact hy (congrArg (fun f : labelSumSpace k C M o base →ₗ[k] closedSpace k C M o base => f z)
      hA).symm

end General

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- On the sphere with one vertex and a loop, the relations that fill in the vertex are zero:
a loop around the vertex is already the dimension of its colour. -/
theorem loopRelations_loopSphere_eq_bot :
    loopRelations k C loopSphere loopSphereOrientation id = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 ?_)
  rintro _ ⟨p, A, G, rfl⟩
  rw [← loops_mk, loops_loopSphere k (IsFusion.unit_end (k := k) (C := C)),
    LinearMap.smul_apply, LinearMap.id_apply, loopAt_of_eq (Subsingleton.elim _ _) A, sub_self]
  exact Submodule.zero_mem _

/-- The orientation of the loop on the sphere with positive dart `0` is the only one. -/
theorem orientation_loopSphere_eq (o : Orientation loopSphere) (ho : o.1 0 = true) :
    o = loopSphereOrientation := by
  refine Subtype.ext (funext fun x => ?_)
  have h1 : o.1 1 = false := by
    have h := o.2 0
    rw [ho] at h
    exact h
  fin_cases x
  · exact ho
  · exact h1

/-- The first side of a face of the loop on the sphere is its only side. -/
theorem base_loopSphere_eq (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f) :
    base = id := by
  have h : ∀ x : Fin 2, loopSphere.face x = x := by decide
  exact funext fun f => (h (base f)).symm.trans (hbase f)

/-- The string-net space of the sphere, for the cell decomposition with one vertex and a loop,
is not zero. -/
theorem nontrivial_closedSpace_loopSphere (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f) :
    Nontrivial (closedSpace k C loopSphere o base) := by
  obtain rfl := orientation_loopSphere_eq o ho
  obtain rfl := base_loopSphere_eq base hbase
  have hπ := bijective_weightedDualGraphMap k (C := C) loopSphere loopSphereOrientation id hbase
    (fun _ => 1) (fun _ => one_ne_zero)
  have hnt := nontrivial_stateSpace k (C := C) loopSphere loopSphereOrientation id
  obtain ⟨x, hx⟩ := exists_ne (0 : labelSumSpace k C loopSphere loopSphereOrientation id)
  refine nontrivial_of_ne (toClosed k C loopSphere loopSphereOrientation id
    (weightedDualGraphMap k loopSphere loopSphereOrientation id (fun _ => 1) x)) 0 fun h0 => hx
        (hπ.1 ?_)
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [crossRelations_eq_loopRelations k C loopSphere loopSphereOrientation id hbase,
    loopRelations_loopSphere_eq_bot, Submodule.mem_bot] at h1
  rw [h1, map_zero]

/-- **The state-sum operator of the cylinder over the sphere with one vertex and a loop is not
zero**, for every spherical fusion category. -/
theorem weightedCylinderSum_loopSphere_ne_zero (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) :
    weightedCylinderSum k loopSphere o base r ≠ 0 :=
  (weightedCylinderSum_ne_zero_iff k loopSphere o base hbase r hr).2
    (nontrivial_closedSpace_loopSphere k o ho base hbase)

end Sphere

end StringNet
