/-
Complete reducibility of weight modules of a quantum group over an arbitrary field.
-/
import Canon.Lemmas.QuantumInvariant.BraidingWord
import Canon.Lemmas.QuantumGroup.TypeOne

/-!
# Complete reducibility of matrix modules without an algebraically closed field

A matrix module of `Uq K (s ^ D) (RootDatum.rootLattice C)`, for a datum of finite type and `s ^ D`
not a root of unity, is semisimple over any field `K` in which `2 ≠ 0`.  The matrices of the
generators also define a module over every larger field, and the singular weight vectors of this
module are combinations of those of the given one.

* `QuantumGroup.exists_map_rep`: the matrices of the generators, carried along a homomorphism of
  fields, define a module at the image of the parameter.
* `QuantumGroup.mem_span_map_of_isSingular`: the singular weight vectors over the larger field.
* `QuantumGroup.isSemisimpleModule_repModule_columnRep`: complete reducibility.
* `QuantumGroup.isTypeOne_repModule_columnRep`: a sum of weight spaces is of type 1.
-/

namespace QuantumGroup

open QuantumInvariant

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The common kernel of some matrices over a larger field is spanned by their common kernel
over the smaller one. -/
theorem mem_span_of_forall_map_mulVec_eq_zero {τ : Type*} (M : τ → Matrix ι ι K) {x : ι → L}
    (hx : ∀ t, ((M t).map φ).mulVec x = 0) :
    x ∈ Submodule.span L {y : ι → L | ∃ z : ι → K, (∀ t, (M t).mulVec z = 0) ∧ y = φ ∘ z} := by
  classical
  let _ : Algebra K L := φ.toAlgebra
  let b := Module.Free.chooseBasis K L
  let S : Finset (Module.Free.ChooseBasisIndex K L) :=
    Finset.univ.biUnion fun a => (b.repr (x a)).support
  have hsum : x = ∑ j ∈ S, b j • (φ ∘ fun a => b.repr (x a) j) := by
    funext a
    have h1 : x a = ∑ j ∈ S, b.repr (x a) j • b j := by
      conv_lhs => rw [← b.linearCombination_repr (x a)]
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_of_support_subset _ (fun j hj => ?_) _ fun j _ => zero_smul K _
      exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hj⟩
    rw [Finset.sum_apply]
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Algebra.smul_def, mul_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, fun t => ?_, rfl⟩)
  funext c
  have h2 : b.repr (((M t).map φ).mulVec x c) j = 0 := by
    rw [hx t, Pi.zero_apply, map_zero, Finsupp.zero_apply]
  have h3 : ((M t).map φ).mulVec x c = ∑ a, M t c a • x a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun a _ => (Algebra.smul_def _ _).symm
  rw [h3, map_sum, Finsupp.finsetSum_apply] at h2
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact h2

/-- A ring homomorphism compatible with a homomorphism of the scalars carries quantum Serre
elements to quantum Serre elements. -/
theorem map_qSerre_ringHom {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra L B]
    (f : A →+* B) (hf : ∀ (c : K) (a : A), f (c • a) = φ c • f a) (v : Kˣ) (n : ℕ) (x y : A) :
    f (qSerre K v n x y) = qSerre L (Units.map φ.toMonoidHom v) n (f x) (f y) := by
  rw [qSerre, qSerre, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hf, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, map_neg, map_one, map_qBinomial]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {s : Kˣ}
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The matrices of the generators of a module, carried along a homomorphism of fields, define
a module at the image of the parameter. -/
theorem exists_map_rep : ∃ ρ' : Uq L ((Units.map φ.toMonoidHom s) ^ C.index)
      (RootDatum.rootLattice C) →ₐ[L] Matrix ι ι L,
    (∀ i, ρ' (Uq.E L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.E K _ (RootDatum.rootLattice C) i)).map φ) ∧
    (∀ i, ρ' (Uq.F L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.F K _ (RootDatum.rootLattice C) i)).map φ) ∧
    ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ := by
  let ψ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →+* Matrix ι ι L :=
    φ.mapMatrix.comp ρ.toRingHom
  have hψ : ∀ (c : K) u, ψ (c • u) = φ c • ψ u := fun c u => by
    change (ρ (c • u)).map φ = φ c • (ρ u).map φ
    rw [map_smul]
    exact Matrix.map_smul' _ _ _ (map_mul φ)
  have hpow : (Units.map φ.toMonoidHom s) ^ C.index = Units.map φ.toMonoidHom (s ^ C.index) :=
    (map_zpow _ _ _).symm
  have hz : ∀ z : ℤ, φ (((s ^ C.index) ^ z : Kˣ) : K) =
      ((((Units.map φ.toMonoidHom s) ^ C.index) ^ z : Lˣ) : L) := fun z => by
    rw [hpow, ← map_zpow (Units.map φ.toMonoidHom)]
    rfl
  have hd : ∀ d : ℕ, Units.map φ.toMonoidHom ((s ^ C.index) ^ d) =
      ((Units.map φ.toMonoidHom s) ^ C.index) ^ d := fun d => by
    rw [hpow, map_pow]
  refine ⟨Uq.lift (fun i => ψ (Uq.E K _ (RootDatum.rootLattice C) i))
    (fun i => ψ (Uq.F K _ (RootDatum.rootLattice C) i))
    (fun γ => ψ (Uq.K K _ (RootDatum.rootLattice C) γ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    fun i => Uq.lift_E .., fun i => Uq.lift_F .., fun γ => Uq.lift_K ..⟩
  · rw [Uq.K_zero, map_one]
  · intro μ ν
    rw [← map_mul, Uq.K_mul_K]
  · intro μ i
    rw [← map_mul, Uq.K_mul_E, hψ, map_mul, hz]
  · intro μ i
    rw [← map_mul, Uq.K_mul_F, hψ, map_mul, hz]
  · intro i
    rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, hψ, map_sub, ← hd]
    congr 1
    rw [map_inv₀, map_sub]
    rfl
  · intro i j hij
    rw [← map_mul, Uq.E_mul_F_comm hij, map_mul]
  · intro i j hij
    rw [← hd, ← map_qSerre_ringHom φ ψ hψ, Uq.qSerre_E hij, map_zero]
  · intro i j hij
    rw [← hd, ← map_qSerre_ringHom φ ψ hψ, Uq.qSerre_F hij, map_zero]

variable {ρ}

/-- Weight vectors are carried to weight vectors of the module over the larger field. -/
theorem isWeightVector_map
    {ρ' : Uq L ((Units.map φ.toMonoidHom s) ^ C.index) (RootDatum.rootLattice C) →ₐ[L]
      Matrix ι ι L}
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    {μ : I → ℤ} {x : ι → K} (hx : IsWeightVector C s ρ μ x) :
    IsWeightVector C (Units.map φ.toMonoidHom s) ρ' μ (φ ∘ x) := by
  intro i
  rw [hK, ← map_zpow, ← map_zpow]
  funext a
  rw [← RingHom.map_mulVec, hx i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  rfl

/-- The module over the larger field is again the sum of its weight spaces. -/
theorem iSup_weightVectors_map
    {ρ' : Uq L ((Units.map φ.toMonoidHom s) ^ C.index) (RootDatum.rootLattice C) →ₐ[L]
      Matrix ι ι L}
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ⨆ μ, weightVectors C (Units.map φ.toMonoidHom s) ρ' μ = ⊤ := by
  have key : ∀ x ∈ ⨆ μ, weightVectors C s ρ μ,
      (φ ∘ x) ∈ ⨆ μ, weightVectors C (Units.map φ.toMonoidHom s) ρ' μ := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx => exact Submodule.mem_iSup_of_mem μ (isWeightVector_map φ hK hx)
    | zero =>
      convert Submodule.zero_mem _
      funext b; exact map_zero φ
    | add x y _ _ hx hy =>
      convert Submodule.add_mem _ hx hy
      funext b; exact map_add φ _ _
  rw [eq_top_iff, ← (Pi.basisFun L ι).span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have h1 := key (Pi.single a 1) (hW ▸ Submodule.mem_top)
  have h2 : φ ∘ (Pi.single a (1 : K) : ι → K) = Pi.basisFun L ι a := by
    funext b
    rw [Pi.basisFun_apply, Function.comp_apply, Pi.single_apply, Pi.single_apply, apply_ite φ,
      map_one, map_zero]
  rw [SetLike.mem_coe, ← h2]
  exact h1

/-- A singular weight vector over the larger field is a combination of images of singular
weight vectors. -/
theorem mem_span_map_of_isSingular
    {ρ' : Uq L ((Units.map φ.toMonoidHom s) ^ C.index) (RootDatum.rootLattice C) →ₐ[L]
      Matrix ι ι L}
    (hE : ∀ i, ρ' (Uq.E L _ (RootDatum.rootLattice C) i) =
      (ρ (Uq.E K _ (RootDatum.rootLattice C) i)).map φ)
    (hK : ∀ γ, ρ' (Uq.K L _ (RootDatum.rootLattice C) γ) =
      (ρ (Uq.K K _ (RootDatum.rootLattice C) γ)).map φ)
    {ν : I → ℤ} {x : ι → L} (hx : IsWeightVector C (Units.map φ.toMonoidHom s) ρ' ν x)
    (hxs : IsSingular C (Units.map φ.toMonoidHom s) ρ' x) :
    x ∈ Submodule.span L
      {y : ι → L | ∃ z, (IsWeightVector C s ρ ν z ∧ IsSingular C s ρ z) ∧ y = φ ∘ z} := by
  let M : I ⊕ I → Matrix ι ι K := fun t => t.elim
    (fun i => ρ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1)) -
      (((s ^ C.index) ^ ((C.d i : ℤ) * ν i) : Kˣ) : K) • 1)
    fun i => ρ (Uq.E K _ (RootDatum.rootLattice C) i)
  have hxM : ∀ t, ((M t).map φ).mulVec x = 0 := by
    rintro (i | i)
    · have h1 : ((M (Sum.inl i)).map φ) =
          (ρ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1))).map φ -
            φ (((s ^ C.index) ^ ((C.d i : ℤ) * ν i) : Kˣ) : K) • 1 := by
        change φ.mapMatrix (_ - _) = _
        rw [map_sub]
        congr 1
        exact (Matrix.map_smul' _ _ _ (map_mul φ)).trans
          (by rw [Matrix.map_one _ φ.map_zero φ.map_one])
      rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hK, hx i, sub_eq_zero]
      congr 1
      rw [← map_zpow, ← map_zpow]
      rfl
    · exact (congrArg (Matrix.mulVec · x) (hE i).symm).trans (hxs i)
  refine Submodule.span_mono ?_ (mem_span_of_forall_map_mulVec_eq_zero φ M hxM)
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ⟨fun i => ?_, fun i => hz (Sum.inr i)⟩, rfl⟩
  have h1 := hz (Sum.inl i)
  simpa [M, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using h1

/-- Over any field in which `2 ≠ 0`, an invariant subspace of a module that is the sum of its
weight spaces which contains the singular weight vectors is the whole space. -/
theorem eq_top_of_forall_isSingular_mem (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {S : Submodule K (ι → K)} (hS : ∀ u, ∀ x ∈ S, (ρ u).mulVec x ∈ S)
    (hsing : ∀ μ z, IsWeightVector C s ρ μ z → IsSingular C s ρ z → z ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← singularSpan_eq_top h2 hC hq hW, singularSpan, Submodule.span_le]
  rintro _ ⟨l, ν, x, hx, hxs, rfl⟩
  exact hS _ x (hsing ν x hx hxs)

variable (ρ) in
/-- **Complete reducibility over any field.**  At a parameter that is not a root of unity, a
matrix module of the quantum group of a datum of finite type is semisimple, over every field in
which `2 ≠ 0`. -/
theorem isSemisimpleModule_repModule_columnRep (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) :
    IsSemisimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C))
      (RepModule (columnRep ρ)) := by
  have : FiniteDimensional K (RepModule (columnRep ρ)) :=
    inferInstanceAs (FiniteDimensional K (ι → K))
  exact Uq.isSemisimpleModule_of_two_ne_zero h2 hC hq (addSubgroup_closure_range_single_one I)

/-- A vector has weight `C.weight μ` in the module given by the matrices exactly if it is a
weight vector of weight `μ`. -/
theorem of_mem_weightSpace_iff {μ : I → ℤ} {x : ι → K} :
    RepModule.of (columnRep ρ) x ∈
        weightSpace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ))
          (C.weight μ) ↔
      x ∈ weightVectors C s ρ μ := by
  refine ⟨fun h i => ?_, fun h γ => ?_⟩
  · have h1 := h (Finsupp.single i 1)
    rw [RepModule.smul_of, columnRep_apply, CartanDatum.weight_single, one_mul, ← map_smul] at h1
    exact (RepModule.of (columnRep ρ)).injective h1
  · rw [RepModule.smul_of, columnRep_apply, K_mulVec_of_mem_weightVectors h γ, ← map_smul,
      CartanDatum.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_mul _]

/-- The module given by matrices that is the sum of its weight spaces is of type 1. -/
theorem isTypeOne_repModule_columnRep (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) := by
  rw [IsTypeOne, eq_top_iff]
  intro v _
  obtain ⟨x, rfl⟩ := (RepModule.of (columnRep ρ)).surjective v
  have hx : x ∈ ⨆ μ, weightVectors C s ρ μ := hW ▸ Submodule.mem_top
  clear * - hx
  induction hx using Submodule.iSup_induction' with
  | mem μ x hx =>
    exact Submodule.subset_span ⟨C.weight μ,
      fun i => by simp, of_mem_weightSpace_iff.2 hx⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end QuantumGroup
