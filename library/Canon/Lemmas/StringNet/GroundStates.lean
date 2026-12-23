import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.TransitionCompose

/-!
# Ground states of the plaquette operators and the state sum of the cylinder

For a spherical fusion category `C` over a field `k` that is algebraically closed, of
characteristic zero, and a cell decomposition of a closed oriented surface, the plaquette
operators of the vertices are commuting projectors of the string-net space of the surface
without the vertices. This file collects the facts that compare the vectors in the range of
all of them, the ground states, with the range of the state sum of the cylinder and with the
string-net space of the closed surface.

## Main results

* `LinearMap.ker_sum_eq_iInf_ker`: in characteristic zero the kernel of a sum of commuting
  projectors is the intersection of their kernels.
* `LinearMap.exists_natCast_eq_of_sum_apply_eq_smul`: an eigenvalue of a sum of commuting
  projectors is a natural number.
* `StringNet.comap_iInf_range_plaquette`: the vectors of the state space whose string net is in
  the range of every plaquette operator are the range of the state sum of the cylinder.
* `StringNet.ker_finsum_one_sub_plaquette`: the kernel of the sum of the operators `1 - B_p` is
  the intersection of the ranges of the operators `B_p`.
* `StringNet.bijective_domRestrict_range_cylinderStateSum`: the map to the string-net space of
  the closed surface restricts to a bijection from the range of the state sum of the cylinder.
* `StringNet.IsTransition.exists_linearEquiv_forall_mem_range`: along a sequence of moves the
  state sum of the cylinder carries the range of the state sum of the first decomposition to
  that of the second, compatibly with the classes of the string nets.
* `StringNet.plaquette_of_eq_loopSphere`, `StringNet.cylinderStateSum_of_eq_loopSphere`,
  `StringNet.finrank_range_cylinderStateSum_of_eq_bigonSphere`: the values for the two
  smallest decompositions of the sphere, for any combinatorial map equal to them.
-/

universe w v u t

/-- An auxiliary step for `LinearMap.ker_sum_eq_iInf_ker`: a positive integer plus a sum of
commuting projectors is injective in characteristic zero. -/
theorem LinearMap.eq_zero_of_natCast_add_one_smul_add_sum_eq_zero {K W ι : Type*} [Field K]
    [CharZero K] [AddCommGroup W] [Module K W] (Q : ι → W →ₗ[K] W) (s : Finset ι)
    (hQ : ∀ i ∈ s, IsIdempotentElem (Q i)) (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j)) :
    ∀ (n : ℕ) (x : W), ((n : K) + 1) • x + ∑ i ∈ s, Q i x = 0 → x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n x hx
    rw [Finset.sum_empty, add_zero] at hx
    exact (smul_eq_zero.1 hx).resolve_left (Nat.cast_add_one_ne_zero n)
  | insert a s ha ih =>
    intro n x hx
    have hQs : ∀ i ∈ s, IsIdempotentElem (Q i) := fun i hi => hQ i (Finset.mem_insert_of_mem hi)
    have hcs : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j) := fun i hi j hj =>
      hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha] at hx
    have hQa : Q a (Q a x) = Q a x :=
      LinearMap.congr_fun (hQ a (Finset.mem_insert_self a s)).eq x
    have hy : Q a x = 0 := by
      refine ih hQs hcs (n + 1) (Q a x) ?_
      have h := congrArg (Q a) hx
      rw [map_add, map_add, map_smul, map_sum, map_zero, hQa] at h
      have hcomm : ∀ i ∈ s, Q a (Q i x) = Q i (Q a x) := fun i hi =>
        LinearMap.congr_fun
          (hc a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)).eq x
      rw [Finset.sum_congr rfl hcomm] at h
      rw [← h, Nat.cast_add, Nat.cast_one, add_smul ((n : K) + 1) 1, one_smul]
      abel
    rw [hy, zero_add] at hx
    exact ih hQs hcs n x hx

/-- In characteristic zero the kernel of a sum of commuting projectors is the intersection of
their kernels. -/
theorem LinearMap.ker_sum_eq_iInf_ker {K W ι : Type*} [Field K] [CharZero K] [AddCommGroup W]
    [Module K W] (Q : ι → W →ₗ[K] W) (s : Finset ι) (hQ : ∀ i ∈ s, IsIdempotentElem (Q i))
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j)) :
    LinearMap.ker (∑ i ∈ s, Q i) = ⨅ i ∈ s, LinearMap.ker (Q i) := by
  classical
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [LinearMap.mem_ker, LinearMap.sum_apply] at hx
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro a ha
    have hQa : Q a (Q a x) = Q a x := LinearMap.congr_fun (hQ a ha).eq x
    refine LinearMap.eq_zero_of_natCast_add_one_smul_add_sum_eq_zero Q (s.erase a)
      (fun i hi => hQ i (Finset.mem_of_mem_erase hi))
      (fun i hi j hj => hc i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)) 0
      (Q a x) ?_
    have h := congrArg (Q a) hx
    rw [map_sum, map_zero, ← Finset.add_sum_erase s _ ha, hQa] at h
    have hcomm : ∀ i ∈ s.erase a, Q a (Q i x) = Q i (Q a x) := fun i hi =>
      LinearMap.congr_fun (hc a ha i (Finset.mem_of_mem_erase hi)).eq x
    rw [Finset.sum_congr rfl hcomm] at h
    rw [Nat.cast_zero, zero_add, one_smul]
    exact h
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker, LinearMap.sum_apply]
    exact Finset.sum_eq_zero hx

/-- An eigenvalue of a sum of commuting projectors is a natural number, at most the number of
the projectors. -/
theorem LinearMap.exists_natCast_eq_of_sum_apply_eq_smul {K W ι : Type*} [Field K]
    [AddCommGroup W] [Module K W] (Q : ι → W →ₗ[K] W) (s : Finset ι)
    (hQ : ∀ i ∈ s, IsIdempotentElem (Q i)) (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j)) :
    ∀ (μ : K) (x : W), x ≠ 0 → ∑ i ∈ s, Q i x = μ • x → ∃ n : ℕ, n ≤ s.card ∧ μ = n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro μ x hx h
    rw [Finset.sum_empty] at h
    exact ⟨0, le_rfl, by rw [Nat.cast_zero]; exact (smul_eq_zero.1 h.symm).resolve_right hx⟩
  | insert a s ha ih =>
    intro μ x hx h
    have hQs : ∀ i ∈ s, IsIdempotentElem (Q i) := fun i hi => hQ i (Finset.mem_insert_of_mem hi)
    have hcs : ∀ i ∈ s, ∀ j ∈ s, Commute (Q i) (Q j) := fun i hi j hj =>
      hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha] at h
    rw [Finset.card_insert_of_notMem ha]
    by_cases hy : Q a x = 0
    · rw [hy, zero_add] at h
      obtain ⟨n, hn, hμ⟩ := ih hQs hcs μ x hx h
      exact ⟨n, hn.trans (Nat.le_succ _), hμ⟩
    · have hQa : Q a (Q a x) = Q a x :=
        LinearMap.congr_fun (hQ a (Finset.mem_insert_self a s)).eq x
      have hcomm : ∀ i ∈ s, Q a (Q i x) = Q i (Q a x) := fun i hi =>
        LinearMap.congr_fun
          (hc a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)).eq x
      have h1 := congrArg (Q a) h
      rw [map_add, hQa, map_sum, map_smul, Finset.sum_congr rfl hcomm] at h1
      obtain ⟨n, hn, hμ⟩ := ih hQs hcs (μ - 1) (Q a x) hy
        (by rw [sub_smul, one_smul, ← h1]; abel)
      exact ⟨n + 1, Nat.succ_le_succ hn, by rw [Nat.cast_add, Nat.cast_one, ← hμ]; ring⟩

/-- A linear map that restricts to a bijection from a subspace to the whole target gives a
bijective map from the subspace. -/
theorem LinearMap.bijective_domRestrict_of_bijOn {K W W' : Type*} [Semiring K] [AddCommMonoid W]
    [Module K W] [AddCommMonoid W'] [Module K W'] (f : W →ₗ[K] W') {p : Submodule K W}
    (h : Set.BijOn f p Set.univ) : Function.Bijective (f.domRestrict p) :=
  ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 hxy), fun y => by
    obtain ⟨x, hx, hxy⟩ := h.surjOn (Set.mem_univ y)
    exact ⟨⟨x, hx⟩, hxy⟩⟩

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A square root of the sum of the squares of the dimensions of the simple objects of a
spherical fusion category in characteristic zero is not zero. -/
theorem ne_zero_of_sq_smul_id_eq_finsum_dim {Dg : k}
    (h : Dg ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out) :
    Dg ≠ 0 := fun h0 => by
  have hne := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, ← sq_eq_finsum_scalarDim_sq k h, h0,
    zero_pow two_ne_zero] at hne
  exact hne rfl

section Ground

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (hbase : ∀ f, M.face (base f) = f)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include hbase in
/-- The range of a plaquette operator consists of the vectors that it fixes. -/
theorem range_plaquette (p : V) :
    LinearMap.range (plaquette k (C := C) M o base p) =
      LinearMap.ker (plaquette k (C := C) M o base p - 1) := by
  rw [LinearMap.IsIdempotentElem.range_eq_ker_one_sub
    (isIdempotentElem_plaquette k M o base hbase p)]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  exact eq_comm

include hbase in
/-- **The ground states are the range of the state sum of the cylinder.** The vectors of the
state space whose string net lies in the range of the plaquette operator of every vertex are
the range of the state sum of the cylinder. -/
theorem comap_iInf_range_plaquette :
    (⨅ p, LinearMap.range (plaquette k (C := C) M o base p)).comap
        (weightedDualGraphMap k M o base r.1) =
      LinearMap.range (weightedCylinderSum k M o base r.1) := by
  have hπ := bijective_weightedDualGraphMap k M o base hbase r.1
    fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)
  have hG := map_range_weightedCylinderSum k M o base hbase r.1
    fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)
  simp_rw [range_plaquette k M o base hbase]
  rw [← hG]
  exact Submodule.comap_map_eq_of_injective hπ.1 _

include hbase in
/-- **The kernel of the Hamiltonian.** The kernel of the sum over the vertices `p` of the
operators `1 - B_p` is the intersection of the ranges of the plaquette operators `B_p`. -/
theorem ker_finsum_one_sub_plaquette :
    LinearMap.ker (∑ᶠ p, (1 - plaquette k (C := C) M o base p)) =
      ⨅ p, LinearMap.range (plaquette k (C := C) M o base p) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [finsum_eq_sum_of_fintype, LinearMap.ker_sum_eq_iInf_ker _ _
    (fun p _ => IsIdempotentElem.one_sub (isIdempotentElem_plaquette k M o base hbase p))
    (fun p _ q _ => (Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right (commute_plaquette k M o base p q)))]
  simp only [Finset.mem_univ, iInf_pos]
  exact iInf_congr fun p => (LinearMap.IsIdempotentElem.range_eq_ker_one_sub
    (isIdempotentElem_plaquette k M o base hbase p)).symm

include hbase in
/-- **The range of the state sum of the cylinder is the string-net space of the closed
surface** (Kirillov, Theorem 5.1): the map that sends a vector of the state space to the class
of its string net restricts to a bijection from the range of the state sum of the cylinder. -/
theorem bijective_domRestrict_range_cylinderStateSum :
    Function.Bijective ((toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1).domRestrict
      (LinearMap.range (weightedCylinderSum k M o base r.1))) :=
  LinearMap.bijective_domRestrict_of_bijOn _
    (bijOn_toClosed_comp_weightedDualGraphMap k M o base hbase r)

end Ground

section Transition

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  (M : CombinatorialMapB D V E F) (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
  {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- Along a sequence of elementary moves from `M` to `M'`, with `f` the state sum of the
cylinder and `R` the relation between the string nets, there is a linear equivalence `T` of the
string-net spaces of the closed surface that respects `R` and such that, for `x` in the range
of the state sum of the cylinder over `M`, the vector `f x` is in the range of the state sum of
the cylinder over `M'` and the class of the string net of `D ^ |V| * D⁻¹ ^ |V'| • f x` is the
image under `T` of the class of the string net of `x`. -/
theorem IsTransition.exists_linearEquiv_forall_mem_range
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1,
      (∀ a b, R a b → T (toClosed k C M o base.1 a) = toClosed k C M' o' base'.1 b) ∧
      ∀ x ∈ LinearMap.range (weightedCylinderSum k M o base.1 r.1),
        f x ∈ LinearMap.range (weightedCylinderSum k M' o' base'.1 r.1) ∧
        toClosed k C M' o' base'.1 (weightedDualGraphMap k M' o' base'.1 r.1
            ((Dg.1 ^ Nat.card V * Dg.1⁻¹ ^ Nat.card V') • f x)) =
          T (toClosed k C M o base.1 (weightedDualGraphMap k M o base.1 r.1 x)) := by
  obtain ⟨T, hR, hT⟩ := h.exists_linearEquiv k r Dg M o base
  have hD : Dg.1 ≠ 0 := ne_zero_of_sq_smul_id_eq_finsum_dim k Dg.2
  refine ⟨T, hR, fun x hx => ⟨(h.bijOn k r Dg M o base).mapsTo hx, ?_⟩⟩
  have h1 := LinearMap.congr_fun hT x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul] at h1
  rw [map_smul, map_smul, mul_smul, h1, smul_smul, ← mul_pow, mul_inv_cancel₀ hD, one_pow,
    one_smul]
  rfl

end Transition

section Sphere

variable (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- An orientation of the loop on the sphere with positive dart `0` is
`StringNet.loopSphereOrientation`. -/
theorem eq_loopSphereOrientation (o : Orientation loopSphere) (ho : o.1 0 = true) :
    o = loopSphereOrientation := by
  refine Subtype.ext (funext fun d => ?_)
  have h1 : o.1 1 = !o.1 0 := o.2 0
  fin_cases d
  · exact ho
  · exact h1.trans (by rw [ho]; rfl)

/-- For a combinatorial map equal to the loop on the sphere, with positive dart `0`, the state
sum of the cylinder is the identity. -/
theorem cylinderStateSum_of_eq_loopSphere {M : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2)}
    (hM : M = loopSphere) (o : Orientation M) (ho : o.1 0 = true) :
    weightedCylinderSum k (C := C) M o id r.1 = LinearMap.id := by
  subst hM
  obtain rfl := eq_loopSphereOrientation o ho
  exact weightedCylinderSum_loopSphere k r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i)

/-- For a combinatorial map equal to the loop on the sphere, with positive dart `0`, the
plaquette operator of the vertex is the identity. -/
theorem plaquette_of_eq_loopSphere {M : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2)}
    (hM : M = loopSphere) (o : Orientation M) (ho : o.1 0 = true) (p : Fin 1) :
    plaquette k (C := C) M o id p = 1 := by
  subst hM
  obtain rfl := eq_loopSphereOrientation o ho
  exact plaquette_loopSphere k p

omit [CharZero k] [IsSpherical C] in
/-- For a combinatorial map equal to the loop on the sphere, with positive dart `0`, the state
space is a line. -/
theorem finrank_stateSpace_of_eq_loopSphere
    {M : CombinatorialMapB (Fin 2) (Fin 1) (Fin 1) (Fin 2)} (hM : M = loopSphere)
    (o : Orientation M) (ho : o.1 0 = true) : Module.finrank k (labelSumSpace k C M o id) = 1 := by
  subst hM
  obtain rfl := eq_loopSphereOrientation o ho
  exact finrank_stateSpace_loopSphere k

/-- For a combinatorial map equal to the sphere with two vertices joined by two edges, the
range of the state sum of the cylinder is a line. -/
theorem finrank_range_cylinderStateSum_of_eq_bigonSphere
    {M : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hM : M = bigonSphere)
    (o : Orientation M) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) :
    Module.finrank k (LinearMap.range (weightedCylinderSum k (C := C) M o ![0, 1] r.1)) = 1 := by
  subst hM
  exact finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 r

end Sphere

/-- For graded vector spaces of a nontrivial finite group and a combinatorial map equal to the
sphere with two vertices joined by two edges, the range of the state sum of the cylinder is not
the whole state space. -/
theorem range_cylinderStateSum_ne_top_of_eq_bigonSphere_vecG {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G] [Nontrivial G]
    (ω : groupCohomology.mulCocycles₃ G kˣ)
    {M : CombinatorialMapB (Fin 4) (Fin 2) (Fin 2) (Fin 2)} (hM : M = bigonSphere)
    (o : Orientation M) (ho0 : o.1 0 = true) (ho3 : o.1 3 = true)
    (r : {r : SimpleClass (VecG k ω) → k //
      ∀ i, r i ^ 2 • 𝟙 (𝟙_ (VecG k ω)) = PivotalCategoryB.dim i.out}) :
    LinearMap.range (weightedCylinderSum k (C := VecG k ω) M o ![0, 1] r.1) ≠ ⊤ := by
  subst hM
  exact range_cylinderStateSum_bigonSphere_vecG_ne_top ω o ho0 ho3 r

end StringNet
