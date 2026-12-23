/-
The state-sum operator of a cylinder is not the identity on the sphere with two vertices.
-/
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.VertexPassing

/-!
# The state-sum operator of a cylinder is not the identity

For a spherical fusion category over an algebraically closed field of characteristic zero, if
the state-sum operator `A` of the cylinder over a cell decomposition is the identity, then
every plaquette operator is the identity, and the map that fills in an erased vertex of valency
two is injective, because its kernel is killed by the plaquette operator of the erased vertex.
For the sphere with two vertices joined by two edges that map goes to the string-net space of
the sphere without one point, which is spanned by one class. So the state space of that
decomposition would have dimension at most one; when it is larger, as for graded vector spaces
of a non-trivial finite group, `A` is not the identity.

## Main statements

* `StringNet.plaquette_eq_one_of_weightedCylinderSum_eq_id`: if `A` is the identity, so is every
  plaquette operator.
* `StringNet.eraseVertexNetOfCompatible_injective_of_weightedCylinderSum_eq_id`: then the map that
  fills in an
  erased vertex is injective.
* `StringNet.exists_eq_smul_mkLoopSphere`: the string-net space of the sphere without the vertex
  of the loop is spanned by one class.
* `StringNet.finrank_stateSpace_bigonSphere_le_one`,
  `StringNet.weightedCylinderSum_bigonSphere_ne_id`: on the sphere with two vertices joined by two
  edges, `A` is not the identity when the state space has dimension greater than one.
-/

universe w v u t

/-- A vector space with an injective linear map to a space spanned by one vector has dimension
at most one. -/
theorem Module.finrank_le_one_of_injective_of_forall_exists_smul {K W W' : Type*} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    (hf : Function.Injective f) (e : W') (he : ∀ y : W', ∃ c : K, y = c • e) :
    Module.finrank K W ≤ 1 := by
  by_cases hW : ∀ x : W, x = 0
  · exact finrank_le_one (0 : W) fun w => ⟨0, by rw [hW w, smul_zero]⟩
  · obtain ⟨x₀, hx₀⟩ := not_forall.1 hW
    obtain ⟨c₀, hc₀⟩ := he (f x₀)
    have hc₀0 : c₀ ≠ 0 := fun h0 => hx₀ (hf (by rw [hc₀, h0, zero_smul, map_zero]))
    refine finrank_le_one x₀ fun w => ?_
    obtain ⟨c, hc⟩ := he (f w)
    refine ⟨c / c₀, hf ?_⟩
    rw [map_smul, hc₀, hc, smul_smul, div_mul_cancel₀ c hc₀0]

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

/-- If the state-sum operator of the cylinder is the identity, every plaquette operator is the
identity. -/
theorem plaquette_eq_one_of_weightedCylinderSum_eq_id (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : F → D) (hbase : ∀ f, M.face (base f) = f)
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hA : weightedCylinderSum k M o base r = LinearMap.id) (p : V) :
    plaquette k (C := C) M o base p = 1 := by
  have hπ := bijective_weightedDualGraphMap k M o base hbase r (ne_zero_of_sq_eq_scalarDim k r hr)
  have hmap := map_range_weightedCylinderSum k M o base hbase r hr
  rw [hA, LinearMap.range_id, Submodule.map_top, LinearMap.range_eq_top.2 hπ.2] at hmap
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) := by
    rw [← hmap]
    exact Submodule.mem_top
  have hp := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx p)
  rw [LinearMap.sub_apply, sub_eq_zero] at hp
  exact hp

/-- If the state-sum operator of the cylinder is the identity for a cell decomposition, the
map that fills in an erased vertex of valency two is injective. -/
theorem eraseVertexNetOfCompatible_injective_of_weightedCylinderSum_eq_id (h : M.IsVertexErasure M'
    ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hA : weightedCylinderSum k M o base r = LinearMap.id) :
    Function.Injective (eraseVertexNetOfCompatible (C := C) k h ho hbase hbase') := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 := LinearMap.mem_ker.1
    (ker_eraseVertexNetOfCompatible_le_ker_plaquette k h ho hbase hbase' (LinearMap.mem_ker.2 hx))
  rw [plaquette_eq_one_of_weightedCylinderSum_eq_id k M o base hbaseM r hr hA] at h1
  exact h1

end General

section Sphere

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The string-net space of the sphere without the vertex of the loop is spanned by the class
of the graph with the unit object on its strand. -/
theorem exists_eq_smul_mkLoopSphere (x : space k C loopSphere loopSphereOrientation id) :
    ∃ c : k, x = c • mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv) := by
  have hx : x ∈ Submodule.span k (Set.range fun G : Graph C loopSphere loopSphereOrientation id =>
      mk k loopSphere loopSphereOrientation id G.1 G.2) := by
    rw [span_range_mk]
    exact Submodule.mem_top
  have hle : Submodule.span k (Set.range fun G : Graph C loopSphere loopSphereOrientation id =>
      mk k loopSphere loopSphereOrientation id G.1 G.2) ≤
      Submodule.span k {mkLoopSphere k (𝟙_ C) (pairVertex (𝟙 (𝟙_ C)) (unitDualIso C).inv)} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, rfl⟩
    obtain ⟨c, hc⟩ := exists_mk_eq_smul_mkLoopSphere k (IsFusion.unit_end (k := k) (C := C))
      G.1 G.2
    exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hx)
  exact ⟨c, hc.symm⟩

/-- If the state-sum operator of the cylinder over the sphere with two vertices joined by two
edges is the identity, the state space of that decomposition has dimension at most one. -/
theorem finrank_stateSpace_bigonSphere_le_one (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hA : weightedCylinderSum k (C := C) bigonSphere o ![0, 1] r = LinearMap.id) :
    Module.finrank k (labelSumSpace k C bigonSphere o ![0, 1]) ≤ 1 := by
  have h1 : o.1 1 = false := by
    have h := o.2 3
    rw [ho3] at h
    exact h
  have ho' : ∀ x : Fin 2, o.1 ((![0, 1] : Fin 2 → Fin 4) x) = loopSphereOrientation.1 x := by
    intro x
    fin_cases x
    · exact ho0
    · exact h1
  have hbaseM : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hπ := bijective_weightedDualGraphMap k (C := C) bigonSphere o ![0, 1] hbaseM r
    (ne_zero_of_sq_eq_scalarDim k r hr)
  have hτ := eraseVertexNetOfCompatible_injective_of_weightedCylinderSum_eq_id k
    bigonSphere_isVertexErasure_loopSphere (o := o) (o' := loopSphereOrientation)
    (base := ![0, 1]) (base' := id) (fun x => (ho' x).symm) hbaseM (by decide) (by decide) r hr
    hA
  exact Module.finrank_le_one_of_injective_of_forall_exists_smul
    ((eraseVertexNetOfCompatible (C := C) k bigonSphere_isVertexErasure_loopSphere (o := o)
      (o' := loopSphereOrientation) (base := ![0, 1]) (base' := id)
      (fun x => (ho' x).symm) (by decide) (by decide)).comp
        (weightedDualGraphMap k bigonSphere o ![0, 1] r)) (hτ.comp hπ.1) _
    (exists_eq_smul_mkLoopSphere k)

/-- **The state-sum operator of the cylinder over the sphere with two vertices joined by two
edges is not the identity** when the state space of that decomposition has dimension greater
than one. -/
theorem weightedCylinderSum_bigonSphere_ne_id (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out)
    (hfin : 1 < Module.finrank k (labelSumSpace k C bigonSphere o ![0, 1])) :
    weightedCylinderSum k (C := C) bigonSphere o ![0, 1] r ≠ LinearMap.id := fun hA =>
  absurd (finrank_stateSpace_bigonSphere_le_one k o ho0 ho3 r hr hA) (not_le.2 hfin)

end Sphere

end StringNet
