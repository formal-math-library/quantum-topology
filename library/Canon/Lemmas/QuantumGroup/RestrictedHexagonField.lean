/-
The hexagon identities for the braiding of the restricted quantum group over an algebraically
closed field, at a parameter that is not a root of unity.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The hexagon identities over a field at a generic parameter

Let `k` be an algebraically closed field of characteristic zero and `s` a unit of `k` such that
`q = s ^ D` is not a root of unity.  For modules of type 1 of the restricted quantum group at
`q` on vector spaces with finite bases, the braiding of the R-matrix along a reduced word of
the longest element of the Weyl group satisfies the two hexagon identities
(`braiding_tensorRep_left_of_field`, `braiding_tensorRep_right_of_field`).

Both sides of each identity are homomorphisms of modules (`isRepHom_braiding_of_field`), and
such a homomorphism out of a tensor product `V ⊗ M` is determined by its values on the tensors
`v ⊗ m` with `v` a weight vector killed by all the `E_i`
(`eq_of_isRepHom_of_forall_E_apply_eq_zero`), or out of `M ⊗ W` by its values on the `m ⊗ u`
with `u` a weight vector killed by all the `F_i` (`eq_of_isRepHom_of_forall_F_apply_eq_zero`):
by complete reducibility such vectors generate the module
(`IsTypeOne.eq_top_of_forall_E_apply_eq_zero_mem`,
`IsTypeOne.eq_top_of_forall_F_apply_eq_zero_mem`).  On these tensors the braiding is the
exchange of the factors times `q^(x, y)` (`braiding_tmul_of_forall_E_apply_eq_zero`,
`braiding_tmul_of_forall_F_apply_eq_zero`), which is additive in the weights.
-/

namespace QuantumGroup

open QuantumInvariant

section MatrixModules

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K}

/-- **The values of the braiding of two matrix modules on lowest weight vectors.**  The
braiding of `V` and `W` along a reduced word of the longest element sends `z ⊗ y` to
`v ^ (κ, ν) • y ⊗ z`, when `z` is a vector of weight `κ` in `V` killed by every `F_i` and `y`
has weight `ν` in `W`. -/
theorem braiding_mulVec_of_forall_F_mulVec_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (hW' : ⨆ μ, weightVectors C s ρ' μ = ⊤) {w : List I}
    (hw : C.IsLongestWord w) {κ ν : I → ℤ} {z : ι → K} {y : ι' → K}
    (hz : IsWeightVector C s ρ κ z) (hy : IsWeightVector C s ρ' ν y)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) :
    (braiding C s ρ ρ' w).mulVec (fun p : ι × ι' => z p.1 * y p.2) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι' × ι => y p.1 * z p.2 := by
  have h := braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors hq
    (iSup_weightVectors_sumRep hW hW') hw (z := Sum.elim z (0 : ι' → K))
    (y := Sum.elim (0 : ι → K) y)
    ((isWeightVector_sumRep_iff κ z 0).2 ⟨hz, (weightVectors C s ρ' κ).zero_mem⟩)
    ((isWeightVector_sumRep_iff ν 0 y).2 ⟨(weightVectors C s ρ ν).zero_mem, hy⟩)
    (fun i => by
      rw [sumRep_mulVec, hzF i, Matrix.mulVec_zero]
      ext (a | a) <;> rfl)
  funext ⟨a', a⟩
  have h' := congrFun h (Sum.inr a', Sum.inl a)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, Pi.smul_apply, braiding_sumRep_apply hq hW hW' hw] at h'
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.smul_apply]
  exact h'

end MatrixModules

namespace Uq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]

/-- **The vectors killed by the `E_i` generate.**  Let `V` be a module of finite dimension of
the quantum group of the root lattice of a Cartan datum of finite type, over an algebraically
closed field in which `2 ≠ 0`, at a parameter which is not a root of unity.  A subspace of `V`
that is stable under the generators `E_i`, `F_i`, `K_μ` and contains every vector killed by all
`E_i` is the whole of `V`, by complete reducibility. -/
theorem eq_top_of_forall_E_apply_eq_zero_mem_of_isFiniteType [IsAlgClosed k]
    [FiniteDimensional k V] (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (π : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) (N : Submodule k V)
    (hE : ∀ i, ∀ v ∈ N, π (E k q (RootDatum.rootLattice C) i) v ∈ N)
    (hF : ∀ i, ∀ v ∈ N, π (F k q (RootDatum.rootLattice C) i) v ∈ N)
    (hK : ∀ μ, ∀ v ∈ N, π (K k q (RootDatum.rootLattice C) μ) v ∈ N)
    (h : ∀ v, (∀ i, π (E k q (RootDatum.rootLattice C) i) v = 0) → v ∈ N) : N = ⊤ := by
  classical
  let _ : Module (Uq k q (RootDatum.rootLattice C)) V := Module.compHom V π.toRingHom
  have hsmul : ∀ (u : Uq k q (RootDatum.rootLattice C)) (v : V), u • v = π u v := fun _ _ => rfl
  have : IsScalarTower k (Uq k q (RootDatum.rootLattice C)) V :=
    ⟨fun a u v => by rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice C).root) = ⊤ :=
    addSubgroup_closure_range_single_one I
  have hspan := span_isPrimitive_eq_top (V := V) h2 hC hq hR
  rw [eq_top_iff]
  rintro v -
  have hv : v ∈ Submodule.span (Uq k q (RootDatum.rootLattice C))
      {v : V | ∃ c m, IsPrimitive q (RootDatum.rootLattice C) v c m} := by
    rw [hspan]
    trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, m, hx⟩ := hx
    exact h x fun i => hx.E_smul i
  | zero => exact N.zero_mem
  | add x y _ _ hx hy => exact N.add_mem hx hy
  | smul u x _ hx => exact smul_mem_of_generators (W := N) hE hF hK u x hx

end Uq

namespace RestrictedUq

open TensorProduct Module

section Decomposition

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
  {V : Type*} [AddCommGroup V] [Module B V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}

/-- In a module of type 1, a vector killed by a family of operators, each of which moves the
weight spaces by an injective map of the weights, is a sum of weight vectors killed by the
family. -/
theorem IsTypeOne.mem_span_of_forall_apply_eq_zero (hρ : IsTypeOne ρ) {J : Type*}
    (A : J → Module.End B V) (sh : J → (I → ℤ) → I → ℤ) (hsh : ∀ j, Function.Injective (sh j))
    (hA : ∀ j x, ∀ v ∈ weightSpace ρ x, A j v ∈ weightSpace ρ (sh j x)) {v : V}
    (hv : ∀ j, A j v = 0) :
    v ∈ Submodule.span B {u : V | (∃ x, u ∈ weightSpace ρ x) ∧ ∀ j, A j u = 0} := by
  classical
  have hmem : v ∈ ⨆ x : I → ℤ, weightSpace ρ x := by
    rw [hρ]
    exact Submodule.mem_top
  obtain ⟨S, hS⟩ := Submodule.exists_finset_of_mem_iSup _ hmem
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hS
  rw [← hμ]
  refine Submodule.sum_mem _ fun x hx => Submodule.subset_span ⟨⟨x, (μ x).2⟩, fun j => ?_⟩
  have h0 : weightProj ρ (sh j x) (A j v) = 0 := by rw [hv j, map_zero]
  rw [← hμ, map_sum, map_sum, Finset.sum_eq_single x] at h0
  · rwa [hρ.weightProj_apply_of_mem (hA j x _ (μ x).2)] at h0
  · intro y _ hyx
    rw [hρ.weightProj_apply_eq_ite (hA j y _ (μ y).2), if_neg fun h => hyx (hsh j h)]
  · intro hx'
    exact absurd hx hx'

end Decomposition

section Generation

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- **The highest weight vectors generate.**  Let `ρ` be a module of type 1 of finite dimension
of the restricted quantum group of a Cartan datum of finite type, over an algebraically closed
field in which `2 ≠ 0`, at a parameter `q = s ^ D` which is not a root of unity.  A subspace
that is stable under the `E_i`, the `F_i` and the `K_μ` and contains every weight vector
killed by all `E_i` is the whole module. -/
theorem IsTypeOne.eq_top_of_forall_E_apply_eq_zero_mem [IsAlgClosed k] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (N : Submodule k V)
    (hE : ∀ i, ∀ v ∈ N, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v ∈ N)
    (hF : ∀ i, ∀ v ∈ N, ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) v ∈ N)
    (hK : ∀ μ, ∀ v ∈ N, ρ (K (RootDatum.rootLattice C) k (s ^ C.index) μ) v ∈ N)
    (h : ∀ x, ∀ v ∈ weightSpace ρ x,
      (∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0) → v ∈ N) : N = ⊤ := by
  have hζ := val_qRoot_sub_val_inv_ne_zero (C := C) hq
  refine Uq.eq_top_of_forall_E_apply_eq_zero_mem_of_isFiniteType h2 hC hq
    (ρ.comp (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ)) N (fun i v hv => ?_)
    (fun i v hv => ?_) (fun μ v hv => ?_) fun v hv => ?_
  · rw [AlgHom.comp_apply, ofUq_E]
    exact hE i v hv
  · rw [AlgHom.comp_apply, ofUq_F]
    exact hF i v hv
  · rw [AlgHom.comp_apply, ofUq_K]
    exact hK μ v hv
  · have hv' : ∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0 := fun i => by
      have h1 := hv i
      rwa [AlgHom.comp_apply, ofUq_E] at h1
    refine Submodule.span_le.2 ?_ (hρ.mem_span_of_forall_apply_eq_zero
      (fun i => ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1))
      (fun i x l => x l + C.cartan l i * ((1 : ℕ) : ℤ))
      (fun i x y hxy => funext fun l => add_right_cancel (congrFun hxy l))
      (fun i x u hu => E_apply_mem_weightSpace_add hu i 1) hv')
    rintro u ⟨⟨x, hu⟩, hu0⟩
    exact h x u hu hu0

/-- **The lowest weight vectors generate.**  Let `ρ` be a module of type 1 of finite dimension
of the restricted quantum group of a Cartan datum of finite type, over an algebraically closed
field in which `2 ≠ 0`, at a parameter `q = s ^ D` which is not a root of unity.  A subspace
that is stable under the `E_i`, the `F_i` and the `K_μ` and contains every weight vector
killed by all `F_i` is the whole module: apply the Chevalley involution. -/
theorem IsTypeOne.eq_top_of_forall_F_apply_eq_zero_mem [IsAlgClosed k] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (N : Submodule k V)
    (hE : ∀ i, ∀ v ∈ N, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v ∈ N)
    (hF : ∀ i, ∀ v ∈ N, ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) v ∈ N)
    (hK : ∀ μ, ∀ v ∈ N, ρ (K (RootDatum.rootLattice C) k (s ^ C.index) μ) v ∈ N)
    (h : ∀ x, ∀ v ∈ weightSpace ρ x,
      (∀ i, ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0) → v ∈ N) : N = ⊤ := by
  have hζ := val_qRoot_sub_val_inv_ne_zero (C := C) hq
  refine Uq.eq_top_of_forall_E_apply_eq_zero_mem_of_isFiniteType h2 hC hq
    ((ρ.comp (ofUq (RootDatum.rootLattice C) k (s ^ C.index) hζ)).comp
      (Uq.chevalleyHom k (s ^ C.index) (RootDatum.rootLattice C))) N (fun i v hv => ?_)
    (fun i v hv => ?_) (fun μ v hv => ?_) fun v hv => ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_E, ofUq_F]
    exact hF i v hv
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_F, ofUq_E]
    exact hE i v hv
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_K, ofUq_K]
    exact hK (-μ) v hv
  · have hv' : ∀ i, ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0 := fun i => by
      have h1 := hv i
      rwa [AlgHom.comp_apply, AlgHom.comp_apply, Uq.chevalleyHom_E, ofUq_F] at h1
    refine Submodule.span_le.2 ?_ (hρ.mem_span_of_forall_apply_eq_zero
      (fun i => ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1))
      (fun i x l => x l - C.cartan l i * ((1 : ℕ) : ℤ))
      (fun i x y hxy => funext fun l => sub_left_injective (congrFun hxy l))
      (fun i x u hu => F_apply_mem_weightSpace_sub hu i 1) hv')
    rintro u ⟨⟨x, hu⟩, hu0⟩
    exact h x u hu hu0

end Generation

section Uniqueness

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {V M N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup M]
  [Module k M] [AddCommGroup N] [Module k N]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {π : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k M}
  {θ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k N}

omit [Algebra ℚ k] in
/-- `K_μ K_(-μ)` acts as the identity. -/
theorem K_apply_K_neg_apply (μ : I →₀ ℤ) (m : M) :
    π (K (RootDatum.rootLattice C) k (s ^ C.index) μ)
      (π (K (RootDatum.rootLattice C) k (s ^ C.index) (-μ)) m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, K_mul_K, add_neg_cancel, K_zero, map_one,
    Module.End.one_apply]

/-- **A homomorphism out of `V ⊗ M` is determined on the highest weight vectors of `V`.**  Let
`V` be a module of type 1 of finite dimension of the restricted quantum group of a Cartan datum
of finite type, over an algebraically closed field in which `2 ≠ 0`, at a parameter
`q = s ^ D` which is not a root of unity.  Two homomorphisms of modules from `V ⊗ M` that agree
on the tensors `v ⊗ m`, with `v` a weight vector killed by all `E_i`, are equal. -/
theorem eq_of_isRepHom_of_forall_E_apply_eq_zero [IsAlgClosed k] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) {f g : V ⊗[k] M →ₗ[k] N} (hf : Hopf.IsRepHom (Hopf.tensorRep ρ π) θ f)
    (hg : Hopf.IsRepHom (Hopf.tensorRep ρ π) θ g)
    (h : ∀ x, ∀ v ∈ weightSpace ρ x,
      (∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0) →
        ∀ m, f (v ⊗ₜ[k] m) = g (v ⊗ₜ[k] m)) : f = g := by
  have hD : ∀ a t, (f - g) (Hopf.tensorRep ρ π a t) = θ a ((f - g) t) := fun a t => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hf.apply, hg.apply, map_sub]
  have hP : ∀ v, v ∈ LinearMap.ker (TensorProduct.curry (f - g)) ↔
      ∀ m, (f - g) (v ⊗ₜ[k] m) = 0 := fun v => by
    rw [LinearMap.mem_ker]
    exact ⟨fun h0 m => by rw [← TensorProduct.curry_apply, h0, LinearMap.zero_apply],
      fun h0 => LinearMap.ext fun m => (TensorProduct.curry_apply _ _ _).trans (h0 m)⟩
  have hKP : ∀ μ, ∀ v ∈ LinearMap.ker (TensorProduct.curry (f - g)),
      ρ (K (RootDatum.rootLattice C) k (s ^ C.index) μ) v ∈
        LinearMap.ker (TensorProduct.curry (f - g)) := fun μ v hv => by
    rw [hP] at hv ⊢
    intro m
    have h1 := hD (K (RootDatum.rootLattice C) k (s ^ C.index) μ)
      (v ⊗ₜ[k] π (K (RootDatum.rootLattice C) k (s ^ C.index) (-μ)) m)
    rwa [tensorRep_K_tmul, K_apply_K_neg_apply, hv, map_zero] at h1
  have htop : LinearMap.ker (TensorProduct.curry (f - g)) = ⊤ := by
    refine hρ.eq_top_of_forall_E_apply_eq_zero_mem h2 hC hq _ (fun i v hv => ?_)
      (fun i v hv => ?_) hKP fun x v hv hv0 => (hP v).2 fun m => ?_
    · have hv' := (hP v).1 hv
      refine (hP _).2 fun m => ?_
      have h1 := hD (E (RootDatum.rootLattice C) k (s ^ C.index) i 1)
        (v ⊗ₜ[k] π (K (RootDatum.rootLattice C) k (s ^ C.index)
          (-(RootDatum.rootLattice C).root i)) m)
      rwa [tensorRep_E_one_tmul, K_apply_K_neg_apply, map_add, hv', hv', add_zero, map_zero]
        at h1
    · have hv' := (hP v).1 hv
      have hv'' := (hP _).1 (hKP (-(RootDatum.rootLattice C).root i) v hv)
      refine (hP _).2 fun m => ?_
      have h1 := hD (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) (v ⊗ₜ[k] m)
      rwa [tensorRep_F_one_tmul, map_add, hv'', hv', add_zero, map_zero] at h1
    · rw [LinearMap.sub_apply, h x v hv hv0 m, sub_self]
  refine TensorProduct.ext' fun v m => sub_eq_zero.1 ?_
  have hv : v ∈ LinearMap.ker (TensorProduct.curry (f - g)) := by
    rw [htop]
    exact Submodule.mem_top
  exact (hP v).1 hv m

/-- **A homomorphism out of `M ⊗ V` is determined on the lowest weight vectors of `V`.**  Let
`V` be a module of type 1 of finite dimension of the restricted quantum group of a Cartan datum
of finite type, over an algebraically closed field in which `2 ≠ 0`, at a parameter
`q = s ^ D` which is not a root of unity.  Two homomorphisms of modules from `M ⊗ V` that agree
on the tensors `m ⊗ v`, with `v` a weight vector killed by all `F_i`, are equal. -/
theorem eq_of_isRepHom_of_forall_F_apply_eq_zero [IsAlgClosed k] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) {f g : M ⊗[k] V →ₗ[k] N} (hf : Hopf.IsRepHom (Hopf.tensorRep π ρ) θ f)
    (hg : Hopf.IsRepHom (Hopf.tensorRep π ρ) θ g)
    (h : ∀ x, ∀ v ∈ weightSpace ρ x,
      (∀ i, ρ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0) →
        ∀ m, f (m ⊗ₜ[k] v) = g (m ⊗ₜ[k] v)) : f = g := by
  have hD : ∀ a t, (f - g) (Hopf.tensorRep π ρ a t) = θ a ((f - g) t) := fun a t => by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, hf.apply, hg.apply, map_sub]
  have hP : ∀ v, v ∈ LinearMap.ker (TensorProduct.curry (f - g)).flip ↔
      ∀ m, (f - g) (m ⊗ₜ[k] v) = 0 := fun v => by
    rw [LinearMap.mem_ker]
    exact ⟨fun h0 m => by
        rw [← TensorProduct.curry_apply, ← LinearMap.flip_apply, h0, LinearMap.zero_apply],
      fun h0 => LinearMap.ext fun m => (LinearMap.flip_apply _ _ _).trans
        ((TensorProduct.curry_apply _ _ _).trans (h0 m))⟩
  have hKP : ∀ μ, ∀ v ∈ LinearMap.ker (TensorProduct.curry (f - g)).flip,
      ρ (K (RootDatum.rootLattice C) k (s ^ C.index) μ) v ∈
        LinearMap.ker (TensorProduct.curry (f - g)).flip := fun μ v hv => by
    rw [hP] at hv ⊢
    intro m
    have h1 := hD (K (RootDatum.rootLattice C) k (s ^ C.index) μ)
      (π (K (RootDatum.rootLattice C) k (s ^ C.index) (-μ)) m ⊗ₜ[k] v)
    rwa [tensorRep_K_tmul, K_apply_K_neg_apply, hv, map_zero] at h1
  have htop : LinearMap.ker (TensorProduct.curry (f - g)).flip = ⊤ := by
    refine hρ.eq_top_of_forall_F_apply_eq_zero_mem h2 hC hq _ (fun i v hv => ?_)
      (fun i v hv => ?_) hKP fun x v hv hv0 => (hP v).2 fun m => ?_
    · have hv' := (hP v).1 hv
      have hv'' := (hP _).1 (hKP ((RootDatum.rootLattice C).root i) v hv)
      refine (hP _).2 fun m => ?_
      have h1 := hD (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) (m ⊗ₜ[k] v)
      rwa [tensorRep_E_one_tmul, map_add, hv'', zero_add, hv', map_zero] at h1
    · have hv' := (hP v).1 hv
      refine (hP _).2 fun m => ?_
      have h1 := hD (F (RootDatum.rootLattice C) k (s ^ C.index) i 1)
        (π (K (RootDatum.rootLattice C) k (s ^ C.index)
          ((RootDatum.rootLattice C).root i)) m ⊗ₜ[k] v)
      have h3 : π (K (RootDatum.rootLattice C) k (s ^ C.index)
          (-(RootDatum.rootLattice C).root i))
          (π (K (RootDatum.rootLattice C) k (s ^ C.index)
            ((RootDatum.rootLattice C).root i)) m) = m := by
        have h4 := K_apply_K_neg_apply (π := π) (-(RootDatum.rootLattice C).root i) m
        rwa [neg_neg] at h4
      rwa [tensorRep_F_one_tmul, h3, map_add, hv', hv', zero_add, map_zero] at h1
    · rw [LinearMap.sub_apply, h x v hv hv0 m, sub_self]
  refine TensorProduct.ext' fun m v => sub_eq_zero.1 ?_
  have hv : v ∈ LinearMap.ker (TensorProduct.curry (f - g)).flip := by
    rw [htop]
    exact Submodule.mem_top
  exact (hP v).1 hv m

end Uniqueness

section Triangular

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- The braiding of two modules of type 1 with finite bases over a field, at a parameter that
is not a root of unity, multiplies `v ⊗ u` by `a` and exchanges the factors as soon as the
braiding of the two matrix modules does so on the coordinates. -/
theorem braiding_tmul_of_braiding_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (b : Basis ι k V) (c : Basis ι' k W) {w : List I}
    (hw : C.IsLongestWord w) {a : k} {v : V} {u : W}
    (h : (QuantumGroup.braiding C s (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) σ c)
          (uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) w).mulVec
        (fun p : ι' × ι => c.equivFun u p.1 * b.equivFun v p.2) =
      a • fun p : ι × ι' => b.equivFun v p.1 * c.equivFun u p.2) :
    braiding C s ρ σ w (v ⊗ₜ[k] u) = a • (u ⊗ₜ[k] v) := by
  have hcoord : (b.tensorProduct c).equivFun (v ⊗ₜ[k] u) =
      fun p : ι × ι' => b.equivFun v p.1 * c.equivFun u p.2 := by
    funext ⟨i, j⟩
    rw [Basis.equivFun_apply, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
    rfl
  have hbr := braiding_of_isLongestWord (C := C) (s := s)
    (ρ := uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) σ c)
    (ρ' := uqMatrix (val_qRoot_sub_val_inv_ne_zero hq) ρ b) hw
  rw [← congr_toMatrixAlgEquiv_rMatrixAlong hq hρ hσ w] at hbr
  rw [hbr, ← Equiv.coe_prodComm, Matrix.submatrix_mulVec_equiv] at h
  have hfun : (fun p : ι' × ι => c.equivFun u p.1 * b.equivFun v p.2) ∘
      ⇑(Equiv.prodComm ι' ι).symm = fun p : ι × ι' => b.equivFun v p.1 * c.equivFun u p.2 :=
    funext fun p => mul_comm _ _
  rw [hfun, Function.comp_id] at h
  have hR : Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (rMatrixAlong C s ρ σ w)
      (v ⊗ₜ[k] u) = a • (v ⊗ₜ[k] u) := by
    apply (b.tensorProduct c).equivFun.injective
    rw [← toMatrixAlgEquiv_mulVec_equivFun, toMatrixAlgEquiv_endTensorEndAlgHom, map_smul,
      hcoord]
    exact h
  rw [braiding, rMatrix_eq_rMatrixAlong s ρ σ hw, LinearMap.comp_apply, hR, map_smul]
  rfl

/-- **The braiding on highest weight vectors.**  Over a field, at a parameter that is not a
root of unity, the braiding of two modules of type 1 with finite bases along a reduced word of
the longest element sends `v ⊗ u` to `q^(x, y) • u ⊗ v`, when `v` is a vector of weight `x`
killed by every `E_i` and `u` has weight `y`. -/
theorem braiding_tmul_of_forall_E_apply_eq_zero
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (b : Basis ι k V) (c : Basis ι' k W) {w : List I} (hw : C.IsLongestWord w) {x y : I → ℤ}
    {v : V} {u : W} (hv : v ∈ weightSpace ρ x)
    (hv0 : ∀ i, ρ (E (RootDatum.rootLattice C) k (s ^ C.index) i 1) v = 0)
    (hu : u ∈ weightSpace σ y) :
    braiding C s ρ σ w (v ⊗ₜ[k] u) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • (u ⊗ₜ[k] v) := by
  refine braiding_tmul_of_braiding_mulVec hq hρ hσ b c hw ?_
  rw [C.scaledWeightForm_comm x y]
  refine braiding_mulVec_of_isSingular hq (iSup_weightVectors_uqMatrix hσ)
    (iSup_weightVectors_uqMatrix hρ) hw (equivFun_mem_weightVectors hu)
    (equivFun_mem_weightVectors hv) fun i => ?_
  change (LinearMap.toMatrixAlgEquiv b (ρ (ofUq (RootDatum.rootLattice C) k (s ^ C.index)
    (val_qRoot_sub_val_inv_ne_zero hq) (Uq.E k _ _ i)))).mulVec (b.equivFun v) = 0
  rw [ofUq_E, toMatrixAlgEquiv_mulVec_equivFun, hv0 i, map_zero]

/-- **The braiding on lowest weight vectors.**  Over a field, at a parameter that is not a
root of unity, the braiding of two modules of type 1 with finite bases along a reduced word of
the longest element sends `v ⊗ u` to `q^(x, y) • u ⊗ v`, when `v` has weight `x` and `u` is a
vector of weight `y` killed by every `F_i`. -/
theorem braiding_tmul_of_forall_F_apply_eq_zero
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (b : Basis ι k V) (c : Basis ι' k W) {w : List I} (hw : C.IsLongestWord w) {x y : I → ℤ}
    {v : V} {u : W} (hv : v ∈ weightSpace ρ x) (hu : u ∈ weightSpace σ y)
    (hu0 : ∀ i, σ (F (RootDatum.rootLattice C) k (s ^ C.index) i 1) u = 0) :
    braiding C s ρ σ w (v ⊗ₜ[k] u) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • (u ⊗ₜ[k] v) := by
  refine braiding_tmul_of_braiding_mulVec hq hρ hσ b c hw ?_
  rw [C.scaledWeightForm_comm x y]
  refine braiding_mulVec_of_forall_F_mulVec_eq_zero hq (iSup_weightVectors_uqMatrix hσ)
    (iSup_weightVectors_uqMatrix hρ) hw (equivFun_mem_weightVectors hu)
    (equivFun_mem_weightVectors hv) fun i => ?_
  change (LinearMap.toMatrixAlgEquiv c (σ (ofUq (RootDatum.rootLattice C) k (s ^ C.index)
    (val_qRoot_sub_val_inv_ne_zero hq) (Uq.F k _ _ i)))).mulVec (c.equivFun u) = 0
  rw [ofUq_F, toMatrixAlgEquiv_mulVec_equivFun, hu0 i, map_zero]

end Triangular

section Hexagon

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype ι''] [DecidableEq ι'']
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- **The first hexagon identity over a field at a generic parameter.**  Let `k` be an
algebraically closed field in which `2 ≠ 0`, `q = s ^ D` not a root of unity, and `ρ`, `σ`,
`τ` modules of type 1 of the restricted quantum group at `q` on vector spaces with finite
bases.  Along a reduced word of the longest element of the Weyl group, the braiding of
`ρ ⊗ σ` and `τ` is the braiding of `σ` and `τ` followed by the braiding of `ρ` and `τ`, up to
the associativity isomorphisms. -/
theorem braiding_tensorRep_left_of_field [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hτ : IsTypeOne τ) (b : Basis ι k U) (c : Basis ι' k V) (d : Basis ι'' k W) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s (Hopf.tensorRep ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  have hρσ : IsTypeOne (Hopf.tensorRep ρ σ) := isTypeOne_tensorRep hρ hσ
  have : FiniteDimensional k W := Module.Finite.of_basis d
  have hρτ := isRepHom_braiding_of_field hq hρ hτ b d hw
  have hστ := isRepHom_braiding_of_field hq hσ hτ c d hw
  refine eq_of_isRepHom_of_forall_F_apply_eq_zero h2 hw.isFiniteType hq hτ
    (isRepHom_braiding_of_field hq hρσ hτ (b.tensorProduct c) d hw)
    ((Hopf.isRepHom_assoc τ ρ σ).comp ((hρτ.tensor (Hopf.IsRepHom.id σ)).comp
      ((Hopf.isRepHom_assoc ρ τ σ).symm.comp (((Hopf.IsRepHom.id ρ).tensor hστ).comp
        (Hopf.isRepHom_assoc ρ σ τ))))) fun z u hu hu0 m => ?_
  refine LinearMap.congr_fun (hρ.ext_tmul hσ
    (f := braiding C s (Hopf.tensorRep ρ σ) τ w ∘ₗ (TensorProduct.mk k (U ⊗[k] V) W).flip u)
    (g := ((TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braiding C s ρ τ w).rTensor V ∘ₗ
      (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braiding C s σ τ w).lTensor U ∘ₗ
      (TensorProduct.assoc k U V W).toLinearMap) ∘ₗ (TensorProduct.mk k (U ⊗[k] V) W).flip u)
    fun x y v hv v' hv' => ?_) m
  have e₁ := braiding_tmul_of_forall_F_apply_eq_zero hq hρσ hτ (b.tensorProduct c) d hw
    (tmul_mem_weightSpace hv hv') hu hu0
  have e₂ := braiding_tmul_of_forall_F_apply_eq_zero hq hσ hτ c d hw hv' hu hu0
  have e₃ := braiding_tmul_of_forall_F_apply_eq_zero hq hρ hτ b d hw hv hu hu0
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, e₁, e₂,
    TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    e₃, ← TensorProduct.smul_tmul', smul_smul]
  rw [C.scaledWeightForm_add_left, zpow_add, Units.val_mul, mul_comm]

/-- **The second hexagon identity over a field at a generic parameter.**  Let `k` be an
algebraically closed field in which `2 ≠ 0`, `q = s ^ D` not a root of unity, and `ρ`, `σ`,
`τ` modules of type 1 of the restricted quantum group at `q` on vector spaces with finite
bases.  Along a reduced word of the longest element of the Weyl group, the braiding of `ρ`
and `σ ⊗ τ` is the braiding of `ρ` and `σ` followed by the braiding of `ρ` and `τ`, up to the
associativity isomorphisms. -/
theorem braiding_tensorRep_right_of_field [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hτ : IsTypeOne τ) (b : Basis ι k U) (c : Basis ι' k V) (d : Basis ι'' k W) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ (Hopf.tensorRep σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap := by
  have hστ : IsTypeOne (Hopf.tensorRep σ τ) := isTypeOne_tensorRep hσ hτ
  have : FiniteDimensional k U := Module.Finite.of_basis b
  have hρτ := isRepHom_braiding_of_field hq hρ hτ b d hw
  have hρσ := isRepHom_braiding_of_field hq hρ hσ b c hw
  refine eq_of_isRepHom_of_forall_E_apply_eq_zero h2 hw.isFiniteType hq hρ
    (isRepHom_braiding_of_field hq hρ hστ b (c.tensorProduct d) hw)
    ((Hopf.isRepHom_assoc σ τ ρ).symm.comp (((Hopf.IsRepHom.id σ).tensor hρτ).comp
      ((Hopf.isRepHom_assoc σ ρ τ).comp ((hρσ.tensor (Hopf.IsRepHom.id τ)).comp
        (Hopf.isRepHom_assoc ρ σ τ).symm)))) fun x u hu hu0 m => ?_
  refine LinearMap.congr_fun (hσ.ext_tmul hτ
    (f := braiding C s ρ (Hopf.tensorRep σ τ) w ∘ₗ TensorProduct.mk k U (V ⊗[k] W) u)
    (g := ((TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braiding C s ρ τ w).lTensor V ∘ₗ
      (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (braiding C s ρ σ w).rTensor W ∘ₗ
      (TensorProduct.assoc k U V W).symm.toLinearMap) ∘ₗ TensorProduct.mk k U (V ⊗[k] W) u)
    fun y z v hv v' hv' => ?_) m
  have e₁ := braiding_tmul_of_forall_E_apply_eq_zero hq hρ hστ b (c.tensorProduct d) hw hu hu0
    (tmul_mem_weightSpace hv hv')
  have e₂ := braiding_tmul_of_forall_E_apply_eq_zero hq hρ hσ b c hw hu hu0 hv
  have e₃ := braiding_tmul_of_forall_E_apply_eq_zero hq hρ hτ b d hw hu hu0 hv'
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, e₁, e₂,
    ← TensorProduct.smul_tmul', map_smul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, e₃,
    TensorProduct.tmul_smul, smul_smul]
  rw [C.scaledWeightForm_add_right, zpow_add, Units.val_mul, mul_comm]

end Hexagon

end RestrictedUq

end QuantumGroup
