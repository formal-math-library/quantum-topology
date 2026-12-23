import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.ClosedIndependent
import Canon.Lemmas.StringNet.CylinderNotIdVecG
import Canon.Lemmas.StringNet.EdgeMoveStateSum
import Canon.Lemmas.StringNet.CylinderTrivial
import Canon.Lemmas.StringNet.LoopSphereCylinder
import Canon.Lemmas.StringNet.SourceRoots
import Canon.Lemmas.StringNet.StateSumLoops
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.StringNet.WeightedDualGraphMap

/-!
# The range of the state sum of a cylinder

For a spherical fusion category over an algebraically closed field of characteristic zero the
state sum of the cylinder over a cell decomposition of a closed oriented surface is a projector
of the state space. This file collects facts on its range.

## Main results

* `LinearMap.bijOn_range_of_comp_eq`: two linear maps that compose to projectors restrict to
  inverse bijections between the ranges of the projectors.
* `StringNet.mem_range_cylinderStateSum_iff`: the range of the state sum of the cylinder
  consists of the vectors that it fixes.
* `StringNet.nonempty_linearEquiv_range_cylinderStateSum`: the ranges for two orientations of
  the edges, two choices of first sides and two choices of square roots are isomorphic.
* `StringNet.bijOn_eraseVertexStateSum`, `StringNet.bijOn_eraseEdgeStateSum_range`: the state
  sums of the cylinders of the moves M1 and M2 restrict to bijections between the ranges.
* `StringNet.finrank_stateSpace_loopSphere`, `StringNet.finrank_range_cylinderStateSum_bigonSphere`:
  for the sphere with one vertex and a loop the state space is a line, and for the sphere with
  two vertices joined by two edges the range of the state sum of the cylinder is a line.
* `StringNet.range_cylinderStateSum_bigonSphere_vecG_ne_top`: for graded vector spaces of a
  nontrivial finite group that line is not the whole state space.
-/

universe w v u t

/-- Let `A` and `A'` be projectors of two modules and `f`, `f'` linear maps between the modules
with `f' ∘ f = A`, `f ∘ f' = A'` and `A' ∘ f = f`. Then `f` restricts to a bijection from the
range of `A` to the range of `A'`. -/
theorem LinearMap.bijOn_range_of_comp_eq {K W W' : Type*} [Semiring K] [AddCommMonoid W]
    [Module K W] [AddCommMonoid W'] [Module K W'] {A : W →ₗ[K] W} {A' : W' →ₗ[K] W'}
    {f : W →ₗ[K] W'} {f' : W' →ₗ[K] W} (hA : A ∘ₗ A = A) (hA' : A' ∘ₗ A' = A')
    (h1 : f' ∘ₗ f = A) (h2 : f ∘ₗ f' = A') (hf : A' ∘ₗ f = f) :
    Set.BijOn f (LinearMap.range A) (LinearMap.range A') := by
  refine ⟨fun x _ => ⟨f x, LinearMap.congr_fun hf x⟩, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ hxy
    have h := congrArg f' hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply f', h1, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply A, hA] at h
  · rintro _ ⟨w, rfl⟩
    refine ⟨A (f' w), LinearMap.mem_range_self _ _, ?_⟩
    have e1 : A (f' w) = f' (f (f' w)) := (LinearMap.congr_fun h1 (f' w)).symm
    have e2 : ∀ z, f (f' z) = A' z := LinearMap.congr_fun h2
    rw [e1, e2, e2]
    exact LinearMap.congr_fun hA' w

/-- Two subspaces between which a linear map restricts to a bijection have the same
dimension. -/
theorem Submodule.finrank_eq_of_bijOn {K W W' : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W') {p : Submodule K W} {q : Submodule K W'}
    (h : Set.BijOn f p q) : Module.finrank K p = Module.finrank K q :=
  (LinearEquiv.ofBijective (f.restrict h.mapsTo)
    ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := h.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).finrank_eq

/-- A subspace from which a linear map restricts to a bijection to the whole target is
isomorphic to the target. -/
theorem Submodule.nonempty_linearEquiv_of_bijOn_univ {K W W' : Type*} [Semiring K]
    [AddCommMonoid W] [Module K W] [AddCommMonoid W'] [Module K W'] (f : W →ₗ[K] W')
    {p : Submodule K W} (h : Set.BijOn f p Set.univ) : Nonempty (p ≃ₗ[K] W') :=
  ⟨LinearEquiv.ofBijective (f.domRestrict p)
    ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 hxy), fun y => by
      obtain ⟨x, hx, hxy⟩ := h.surjOn (Set.mem_univ y)
      exact ⟨⟨x, hx⟩, hxy⟩⟩⟩

/-- A nonzero vector space with an injective linear map to a space spanned by one vector is a
line. -/
theorem Module.finrank_eq_one_of_injective_of_forall_exists_smul {K W W' : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Nontrivial W] [AddCommGroup W'] [Module K W']
    (f : W →ₗ[K] W') (hf : Function.Injective f) (e : W') (he : ∀ y : W', ∃ c : K, y = c • e) :
    Module.finrank K W = 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : W)
  obtain ⟨c₀, hc₀⟩ := he (f x₀)
  have hc₀0 : c₀ ≠ 0 := fun h0 => hx₀ (hf (by rw [hc₀, h0, zero_smul, map_zero]))
  refine finrank_eq_one x₀ hx₀ fun w => ?_
  obtain ⟨c, hc⟩ := he (f w)
  refine ⟨c / c₀, hf ?_⟩
  rw [map_smul, hc₀, hc, smul_smul, div_mul_cancel₀ c hc₀0]

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Range

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include hbase in
/-- The range of the state sum of the cylinder consists of the vectors that it fixes. -/
theorem mem_range_cylinderStateSum_iff (x : labelSumSpace k C M o base) :
    x ∈ LinearMap.range (weightedCylinderSum k M o base r.1) ↔
      weightedCylinderSum k M o base r.1 x = x :=
  ⟨fun ⟨y, hy⟩ => by
    rw [← hy]
    exact LinearMap.congr_fun (cylinderStateSum_comp_cylinderStateSum k M o base hbase r) y,
    fun h => ⟨x, h⟩⟩

omit [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- A square root of the sum of the squares of the dimensions of the simple objects exists. -/
theorem exists_sq_smul_id_eq_finsum_dim :
    ∃ a : k, a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) (n := 2) two_pos
  refine ⟨a, ?_⟩
  rw [ha, finsum_smul]
  refine finsum_congr fun i => ?_
  rw [← scalarDim_smul_id k i.out, Linear.smul_comp, Linear.comp_smul, Category.comp_id,
    smul_smul, sq]

omit [CharZero k] [IsSpherical C] in
include hbase in
/-- The choice of the square roots moves the range of the state sum of the cylinder by signs:
for two choices `r` and `r'` of square roots of the dimensions there is an automorphism of the
state space that multiplies the summand of every labelling by a sign and carries the range of
the state sum of the cylinder for `r'` to the range of that for `r`. -/
theorem exists_linearEquiv_map_range_cylinderStateSum_eq
    (r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ T : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        T (labelIncl k C M o base l x) = labelIncl k C M o base l x ∨
          T (labelIncl k C M o base l x) = -labelIncl k C M o base l x) ∧
      (LinearMap.range (weightedCylinderSum k M o base r'.1)).map T.toLinearMap =
        LinearMap.range (weightedCylinderSum k M o base r.1) := by
  have hr : ∀ i, r.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  have hr' : ∀ i, r'.1 i ^ 2 = PivotalCategoryB.scalarDim k i.out := fun i =>
    sq_eq_scalarDim_of_smul_id_eq_dim k (r'.2 i)
  have hr0 : ∀ i : SimpleClass C, r.1 i ≠ 0 := fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  obtain ⟨T, hT, hπ⟩ := exists_weightedDualGraphMap_eq_comp_of_sq_eq (M := M) (o := o)
    (base := base) r.1 r'.1 hr0 fun i => (hr' i).trans (hr i).symm
  have hTA : ∀ x, T (weightedCylinderSum k M o base r'.1 x) =
      weightedCylinderSum k M o base r.1 (T x) := by
    intro x
    refine (bijective_weightedDualGraphMap k M o base hbase r.1 hr0).1 ?_
    have h := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase
      r.1 hr)
    have h' := LinearMap.congr_fun (weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase
      r'.1 hr')
    have hπ' : ∀ y, weightedDualGraphMap k M o base r.1 (T y) =
        weightedDualGraphMap k M o base r'.1 y := fun y => (LinearMap.congr_fun hπ y).symm
    have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
    have := Fintype.ofFinite (V → SimpleClass C)
    simp only [LinearMap.comp_apply, finsum_eq_sum_of_fintype,
      LinearMap.smul_apply, LinearMap.sum_apply] at h h'
    exact (hπ' _).trans ((h' x).trans ((h (T x)).trans (by simp only [hπ'])).symm)
  refine ⟨T, hT, le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨T y, (hTA y).symm⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨weightedCylinderSum k M o base r'.1 (T.symm y), LinearMap.mem_range_self _ _, ?_⟩
    exact (hTA (T.symm y)).trans (by rw [LinearEquiv.apply_symm_apply])

include hbase in
/-- The range of the state sum of the cylinder is isomorphic to the string-net space of the
closed surface. -/
theorem nonempty_linearEquiv_range_cylinderStateSum_closedSpace :
    Nonempty (LinearMap.range (weightedCylinderSum k M o base r.1) ≃ₗ[k]
      closedSpace k C M o base) :=
  Submodule.nonempty_linearEquiv_of_bijOn_univ _
    (bijOn_toClosed_comp_weightedDualGraphMap k M o base hbase r)

include hbase in
/-- The ranges of the state sums of the cylinder for two orientations of the edges, two choices
of first sides of the faces and two choices of square roots of the dimensions are isomorphic:
both are isomorphic to the string-net space of the closed surface, which does not depend on
these choices. -/
theorem nonempty_linearEquiv_range_cylinderStateSum (o' : Orientation M) (base' : F → D)
    (hbase' : ∀ f, M.face (base' f) = f)
    (r' : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Nonempty (LinearMap.range (weightedCylinderSum k M o base r.1) ≃ₗ[k]
      LinearMap.range (weightedCylinderSum k M o' base' r'.1)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_range_cylinderStateSum_closedSpace k M o base hbase r
  obtain ⟨e'⟩ := nonempty_linearEquiv_range_cylinderStateSum_closedSpace k M o' base' hbase' r'
  obtain ⟨T, -⟩ := exists_linearEquiv_reorientRebase k (C := C) o o'
    (base := base) (base' := base') fun f => (hbase f).trans (hbase' f).symm
  exact ⟨(e.trans T).trans e'.symm⟩

end Range

section Moves

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})

/-- The state sum of the cylinder from a cell decomposition to the decomposition with a vertex
of valency two erased restricts to a bijection from the range of the state sum of the cylinder
over the first to the range of the state sum of the cylinder over the second (Balsam and
Kirillov, Theorem 4.4 (4), for the move M1). -/
theorem bijOn_eraseVertexStateSum
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f)
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    Set.BijOn (eraseVertexStateSum k h ho hbase hbase' r Dg)
      (LinearMap.range (weightedCylinderSum k M o base r.1))
      (LinearMap.range (weightedCylinderSum k M' o' base' r.1)) :=
  LinearMap.bijOn_range_of_comp_eq
    (cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩)
    (cylinderStateSum_comp_cylinderStateSum k M' o' base' hbase' ⟨r.1, r.2.1⟩)
    (addVertexStateSum_comp_eraseVertexStateSum k h ho hbaseM hbase hbase' r Dg)
    (eraseVertexStateSum_comp_addVertexStateSum k h ho hbaseM hbase hbase' r Dg)
    (cylinderStateSum_comp_eraseVertexStateSum k h ho hbaseM hbase hbase' r Dg)

/-- The state sum of the cylinder from a cell decomposition to the decomposition with an edge
between two different faces erased restricts to a bijection from the range of the state sum of
the cylinder over the first to the range of the state sum of the cylinder over the second
(Balsam and Kirillov, Theorem 4.4 (4), for the move M2). -/
theorem bijOn_eraseEdgeStateSum_range
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    Set.BijOn (eraseEdgeStateSum k h ho hd hd' hbase hbase' r)
      (LinearMap.range (weightedCylinderSum k M o base r.1))
      (LinearMap.range (weightedCylinderSum k M' o' base' r.1)) :=
  LinearMap.bijOn_range_of_comp_eq
    (cylinderStateSum_comp_cylinderStateSum k M o base hbaseM ⟨r.1, r.2.1⟩)
    (cylinderStateSum_comp_cylinderStateSum k M' o' base' hbase' ⟨r.1, r.2.1⟩)
    (addEdgeStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r)
    (eraseEdgeStateSum_comp_addEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r)
    (cylinderStateSum_comp_eraseEdgeStateSum k h ho hbaseM hd hd' hbase hbase' r)

end Moves

section Sphere

omit [CharZero k] [IsSpherical C] in
/-- The state space of the sphere with one vertex and a loop is a line. -/
theorem finrank_stateSpace_loopSphere :
    Module.finrank k (labelSumSpace k C loopSphere loopSphereOrientation id) = 1 := by
  have hbase : ∀ f, loopSphere.face ((id : Fin 2 → Fin 2) f) = f := by decide
  have hπ := bijective_weightedDualGraphMap k (C := C) loopSphere loopSphereOrientation id hbase
    (fun _ => 1) (fun _ => one_ne_zero)
  have hnt := nontrivial_stateSpace k (C := C) loopSphere loopSphereOrientation id
  exact Module.finrank_eq_one_of_injective_of_forall_exists_smul
    (weightedDualGraphMap k loopSphere loopSphereOrientation id fun _ => 1) hπ.1 _
    (exists_eq_smul_mkLoopSphere k)

/-- The range of the state sum of the cylinder over the sphere with two vertices joined by two
edges is a line: the state sum of the cylinder to the sphere with one vertex and a loop maps
it bijectively to the state space of that decomposition. -/
theorem finrank_range_cylinderStateSum_bigonSphere (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Module.finrank k (LinearMap.range (weightedCylinderSum k (C := C) bigonSphere o ![0, 1] r.1)) =
      1 := by
  have h1 : o.1 1 = false := by
    have h := o.2 3
    rw [ho3] at h
    exact h
  have ho' : ∀ x : Fin 2, loopSphereOrientation.1 x = o.1 ((![0, 1] : Fin 2 → Fin 4) x) := by
    intro x
    fin_cases x
    · exact ho0.symm
    · exact h1.symm
  have hbaseM : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide
  have hbase' : ∀ f, loopSphere.face ((id : Fin 2 → Fin 2) f) = f := by decide
  obtain ⟨a, ha⟩ := exists_sq_smul_id_eq_finsum_dim k (C := C)
  -- the dimension of the range does not depend on the roots: take roots equal on dual objects
  obtain ⟨r₀, hr₀, -, hdual⟩ := exists_sq_smul_id_eq_dim_and_unit_and_dual k C
  obtain ⟨e⟩ := nonempty_linearEquiv_range_cylinderStateSum k bigonSphere o ![0, 1] (by decide) r o
    ![0, 1] (by decide) ⟨r₀, hr₀⟩
  rw [e.finrank_eq]
  have hbij := bijOn_eraseVertexStateSum k ⟨r₀, hr₀, hdual⟩
    bigonSphere_isVertexErasure_loopSphere (o := o)
    (o' := loopSphereOrientation) (base := ![0, 1]) (base' := id) ho' hbaseM (by decide) hbase'
    ⟨a, ha⟩
  have htop : LinearMap.range (weightedCylinderSum k (C := C) loopSphere loopSphereOrientation id
      r₀) = ⊤ := by
    have hid : weightedCylinderSum k (C := C) loopSphere loopSphereOrientation id r₀ =
        LinearMap.id :=
      weightedCylinderSum_loopSphere k r₀ fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (hr₀ i)
    rw [hid, LinearMap.range_id]
  rw [Submodule.finrank_eq_of_bijOn _ hbij, htop, finrank_top, finrank_stateSpace_loopSphere]

end Sphere

end StringNet

namespace StringNet

universe u₁ v₁

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG CombinatorialMapB

/-- For graded vector spaces of a nontrivial finite group, the range of the state sum of the
cylinder over the sphere with two vertices joined by two edges is not the whole state space:
it is a line in a space of dimension the order of the group. -/
theorem range_cylinderStateSum_bigonSphere_vecG_ne_top {k : Type u₁} [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type v₁} [Group G] [Finite G] [Nontrivial G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (o : Orientation bigonSphere) (ho0 : o.1 0 = true)
    (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out}) :
    LinearMap.range (weightedCylinderSum k (C := VecG k ω) bigonSphere o ![0, 1] r.1) ≠ ⊤ := by
  intro htop
  have h1 := finrank_range_cylinderStateSum_bigonSphere k (C := VecG k ω) o ho0 ho3 r
  rw [htop, finrank_top] at h1
  exact absurd h1 (ne_of_gt (one_lt_finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3))

end StringNet
