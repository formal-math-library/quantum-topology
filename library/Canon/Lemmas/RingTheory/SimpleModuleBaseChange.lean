import Canon.Lemmas.Tilting.FiltrationBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple modules with scalar endomorphisms and extension of scalars

Let `A` be an algebra over a field `k` and `M` a finite-dimensional `A`-module.  For a field
extension `K` of `k` the module `K ⊗ M` over `K ⊗ A` is `Tilting.baseChangeModule k K A M`.

If `M` is simple and its `A`-linear endomorphisms are the scalars of `k`, then `K ⊗ M` is simple
over `K ⊗ A` for every `K`: by the density theorem `A` maps onto the `k`-linear endomorphisms of
`M`, so `K ⊗ A` moves any non-zero vector of `K ⊗ M` to any other.  Conversely, if `M` is simple
and `K ⊗ M` is simple for an algebraic closure `K` of `k`, the endomorphisms of `M` are scalars:
the extension of an endomorphism `φ` is a scalar `t` of `K` by Schur's lemma, so `1 ⊗ φ m = t ⊗ m`
and `φ m` is a `k`-multiple `c m` of `m`; then `φ - c` has a kernel and vanishes.

## Main results

* `IsSimpleModule.exists_smul_eq_of_end_eq_smul`: the density statement.
* `IsSimpleModule.baseChange_of_end_eq_smul`: extension of scalars keeps such a module simple.
* `IsSimpleModule.of_baseChange_self`: extension of scalars to `k` itself changes nothing.
* `IsSimpleModule.exists_end_eq_smul_of_baseChange_algebraicClosure`: the converse.
-/

open TensorProduct

namespace IsSimpleModule

variable {k A M : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- Density: if the endomorphisms of a simple finite-dimensional module `M` over a `k`-algebra
`A` are scalars, every `k`-linear endomorphism of `M` is the action of an element of `A`. -/
theorem exists_smul_eq_of_end_eq_smul [FiniteDimensional k M] [IsSimpleModule A M]
    (hend : ∀ φ : M →ₗ[A] M, ∃ c : k, ∀ m, φ m = c • m) (g : M →ₗ[k] M) :
    ∃ a : A, ∀ m, a • m = g m := by
  let f : Module.End (Module.End A M) M :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun φ m => by
        obtain ⟨c, hc⟩ := hend φ
        simp only [Module.End.smul_def, hc, map_smul, RingHom.id_apply] }
  let b := Module.finBasis k M
  classical
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image b)
  refine ⟨a, fun m => ?_⟩
  have h2 : Algebra.lsmul k k M a = g := b.ext fun i => by
    rw [Algebra.lsmul_coe]
    exact (ha (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  rw [← h2, Algebra.lsmul_coe]

/-- If the endomorphisms of a simple finite-dimensional module `M` over a `k`-algebra `A` are
scalars, then for every field extension `K` of `k` the module `K ⊗ M` over `K ⊗ A` is simple. -/
theorem baseChange_of_end_eq_smul [FiniteDimensional k M] [IsSimpleModule A M]
    (hend : ∀ φ : M →ₗ[A] M, ∃ c : k, ∀ m, φ m = c • m) (K : Type*) [Field K] [Algebra k K] :
    @IsSimpleModule (K ⊗[k] A) _ (K ⊗[k] M) _ (Tilting.baseChangeModule k K A M) := by
  let _ := Tilting.baseChangeModule k K A M
  have hM : Nontrivial M := IsSimpleModule.nontrivial A M
  let b := Module.finBasis k M
  let B := b.baseChange K
  have hB : ∀ i, B i = (1 : K) ⊗ₜ[k] b i := fun i => Module.Basis.baseChange_apply K b i
  have hnt : Nontrivial (K ⊗[k] M) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos
  have hsum : ∀ z : K ⊗[k] M, z = ∑ i, (B.repr z i) ⊗ₜ[k] b i := fun z => by
    conv_lhs => rw [← B.sum_repr z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hsmul : ∀ (c d : K) (a : A) (m : M),
      (c ⊗ₜ[k] a : K ⊗[k] A) • (d ⊗ₜ[k] m : K ⊗[k] M) = (c * d) ⊗ₜ[k] (a • m) :=
    fun c d a m => Tilting.baseChangeAction_tmul c d a m
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hnt, fun x hx y => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (Module.finrank k M) → K, ∀ i, c i = B.repr x i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (B.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => (hc i).symm.trans (hcon i)))
  have hx' : x = ∑ i, c i ⊗ₜ[k] b i := by simp only [hc]; exact hsum x
  choose a ha using fun l => exists_smul_eq_of_end_eq_smul hend ((b.coord j).smulRight (b l))
  have hab : ∀ l i, a l • b i = if i = j then b l else 0 := fun l i => by
    rw [ha, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨∑ l, (B.repr y l * (c j)⁻¹) ⊗ₜ[k] a l, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, Finset.sum_smul]
  conv_rhs => rw [hsum y]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hx', Finset.smul_sum, Finset.sum_eq_single j]
  · rw [hsmul, hab, if_pos rfl, inv_mul_cancel_right₀ hj]
  · intro i _ hij
    rw [hsmul, hab, if_neg hij, TensorProduct.tmul_zero]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

variable (k A M) in
/-- Over the base field itself extension of scalars changes nothing: the action of `k ⊗ A` on
`k ⊗ M` is that of `A` on `M`. -/
theorem lid_baseChangeAction (r : k ⊗[k] A) (x : k ⊗[k] M) :
    TensorProduct.lid k M (Tilting.baseChangeAction k k A M r x) =
      Algebra.TensorProduct.lid k A r • TensorProduct.lid k M x := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, zero_smul]
  | add r₁ r₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, map_add, add_smul, h₁, h₂]
  | tmul c a =>
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, smul_add, h₁, h₂]
    | tmul d m =>
      rw [Tilting.baseChangeAction_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        Algebra.TensorProduct.lid_tmul, smul_assoc, mul_smul, smul_comm d a m]

/-- If the extension of scalars of `M` to `k` itself is simple over `k ⊗ A`, then `M` is simple
over `A`. -/
theorem of_baseChange_self
    (h : @IsSimpleModule (k ⊗[k] A) _ (k ⊗[k] M) _ (Tilting.baseChangeModule k k A M)) :
    IsSimpleModule A M := by
  let _ := Tilting.baseChangeModule k k A M
  rw [isSimpleModule_iff_toSpanSingleton_surjective] at h ⊢
  obtain ⟨hnt, h⟩ := h
  refine ⟨(TensorProduct.lid k M).symm.toEquiv.nontrivial, fun m hm m' => ?_⟩
  obtain ⟨r, hr⟩ := h ((TensorProduct.lid k M).symm m)
    (fun h0 => hm ((TensorProduct.lid k M).symm.map_eq_zero_iff.mp h0))
    ((TensorProduct.lid k M).symm m')
  refine ⟨Algebra.TensorProduct.lid k A r, ?_⟩
  have h1 := congrArg (TensorProduct.lid k M) hr
  rw [LinearMap.toSpanSingleton_apply] at h1
  change TensorProduct.lid k M (Tilting.baseChangeAction k k A M r _) = _ at h1
  rw [lid_baseChangeAction, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1
  rw [LinearMap.toSpanSingleton_apply, h1]

/-- If a simple finite-dimensional module `M` over a `k`-algebra `A` stays simple after
extension of scalars to an algebraic closure of `k`, its endomorphisms are scalars. -/
theorem exists_end_eq_smul_of_baseChange_algebraicClosure [FiniteDimensional k M]
    [IsSimpleModule A M]
    (h : @IsSimpleModule (AlgebraicClosure k ⊗[k] A) _ (AlgebraicClosure k ⊗[k] M) _
      (Tilting.baseChangeModule k (AlgebraicClosure k) A M))
    (φ : M →ₗ[A] M) : ∃ c : k, ∀ m, φ m = c • m := by
  let _ := Tilting.baseChangeModule k (AlgebraicClosure k) A M
  have hst : IsScalarTower (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A)
      (AlgebraicClosure k ⊗[k] M) := ⟨fun c r x => by
    change Tilting.baseChangeAction k (AlgebraicClosure k) A M (c • r) x =
      c • Tilting.baseChangeAction k (AlgebraicClosure k) A M r x
    rw [map_smul, LinearMap.smul_apply]⟩
  obtain ⟨t, ht⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
    (A := AlgebraicClosure k ⊗[k] A) (V := AlgebraicClosure k ⊗[k] M) (AlgebraicClosure k)).2
    (Tilting.baseChangeMap k (AlgebraicClosure k) A φ)
  have hM : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have h1 : t ⊗ₜ[k] m = (1 : AlgebraicClosure k) ⊗ₜ[k] φ m := by
    have h0 := congrArg (fun G => G ((1 : AlgebraicClosure k) ⊗ₜ[k] m)) ht
    rw [Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h0
    exact h0.trans (Tilting.baseChangeMap_tmul k (AlgebraicClosure k) A φ 1 m)
  have h2 : φ m ∈ Submodule.span k {m} := by
    by_contra hn
    obtain ⟨ψ, hψ, hψ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hψm : ψ m = 0 := by
      have h3 : ψ m ∈ (Submodule.span k {m}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self m)
      rwa [hψ', Submodule.mem_bot] at h3
    have h4 := congrArg (fun z => TensorProduct.rid k (AlgebraicClosure k)
      (LinearMap.lTensor (AlgebraicClosure k) ψ z)) h1
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hψm, zero_smul] at h4
    exact hψ ((smul_eq_zero.mp h4.symm).resolve_right one_ne_zero)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h2
  refine ⟨c, fun m' => ?_⟩
  rcases LinearMap.bijective_or_eq_zero (φ - algebraMap k (Module.End A M) c) with h5 | h5
  · exfalso
    refine hm (h5.1 ?_)
    rw [map_zero, LinearMap.sub_apply, Module.algebraMap_end_apply, hc, sub_self]
  · have h6 := congrArg (fun G => G m') h5
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.zero_apply] at h6
    exact sub_eq_zero.mp h6

end IsSimpleModule
