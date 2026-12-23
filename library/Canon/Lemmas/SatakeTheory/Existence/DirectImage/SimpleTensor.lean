/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tensor products of simple modules

Let `M` be a simple module over `A` and `N` one over `B`, with actions of a field `k`. If all
endomorphisms of `M` are scalars, the density theorem shows that a subgroup of `M ⊗ N` stable under
`A` is stable under all linear endomorphisms of `M`, so it contains a tensor `m ⊗ n` with `n ≠ 0`
for every `m`; if it is stable under `B` as well it is everything.

## Main results

* `SatakeTheory.rTensor_mem_of_smul_mem`
* `SatakeTheory.eq_bot_or_eq_top_of_smul_mem`
-/

namespace SatakeTheory

open TensorProduct

variable {k A B M N : Type*} [Field k] [Ring A] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

/-- A tensor product of vector spaces is non-zero exactly when both are. -/
theorem nontrivial_tensorProduct_iff : Nontrivial (M ⊗[k] N) ↔ Nontrivial M ∧ Nontrivial N := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun ⟨_, _⟩ => inferInstance⟩
  · exact not_subsingleton_iff_nontrivial.1 fun _ => not_subsingleton (M ⊗[k] N) inferInstance
  · exact not_subsingleton_iff_nontrivial.1 fun _ => not_subsingleton (M ⊗[k] N) inferInstance

/-- A tensor of non-zero vectors is non-zero. -/
theorem tmul_ne_zero {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) : m ⊗ₜ[k] n ≠ 0 := fun h => by
  classical
  let b := Module.Basis.ofVectorSpace k M
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 (b.repr.map_ne_zero_iff.2 hm)
  refine smul_ne_zero hi hn ?_
  rw [← TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, h, map_zero, Finsupp.zero_apply]

variable [Module A M] [SMulCommClass k A M] [IsSimpleModule A M]
  (hM : ∀ f : M →ₗ[A] M, ∃ r : k, ∀ m, f m = r • m) {K : AddSubgroup (M ⊗[k] N)}
  (hA : ∀ (a : A), ∀ t ∈ K, a • t ∈ K)

include hM hA

/-- A subgroup of `M ⊗ N` stable under `A` is stable under the linear maps of `M`, if `M` is simple
with scalar endomorphisms. -/
theorem rTensor_mem_of_smul_mem (f : M →ₗ[k] M) {t : M ⊗[k] N} (ht : t ∈ K) :
    f.rTensor N t ∈ K := by
  classical
  let F : Module.End (Module.End A M) M :=
    { f with
      map_smul' := fun g m => by
        obtain ⟨r, hr⟩ := hM g
        exact (congrArg f (hr m)).trans ((f.map_smul r m).trans (hr (f m)).symm) }
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  obtain ⟨a, ha⟩ := jacobson_density F (s.image Prod.fst)
  have h : f.rTensor N t = a • t := by
    rw [hs, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] i.2) (ha i.1 (Finset.mem_image_of_mem _ hi))
  exact h ▸ hA a t ht

variable [Ring B] [Module B N] [IsSimpleModule B N]

/-- **A tensor product of simple modules is simple** if all endomorphisms of the first are
scalars. -/
theorem eq_bot_or_eq_top_of_smul_mem
    (hB : ∀ (b : B) (m : M) (n : N), m ⊗ₜ n ∈ K → m ⊗ₜ (b • n) ∈ K) : K = ⊥ ∨ K = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hK => ?_
  obtain ⟨t, ht, ht0⟩ := (AddSubgroup.bot_or_exists_ne_zero K).resolve_left hK
  let b := Module.Basis.ofVectorSpace k M
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1
    ((TensorProduct.equivFinsuppOfBasisLeft (N := N) b).map_ne_zero_iff.2 ht0)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, Finsupp.zero_apply] at hi
  let S : Submodule B N :=
    { carrier := {n | ∀ m : M, m ⊗ₜ n ∈ K}
      add_mem' := fun hx hy m => by rw [TensorProduct.tmul_add]; exact K.add_mem (hx m) (hy m)
      zero_mem' := fun m => by rw [TensorProduct.tmul_zero]; exact K.zero_mem
      smul_mem' := fun c n hn m => hB c m n (hn m) }
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h => hi <| by
    refine (Submodule.mem_bot B).1 (h ▸ fun m => ?_)
    convert rTensor_mem_of_smul_mem hM hA ((b.coord i).smulRight m) ht using 1
    clear ht ht0 hi
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [TensorProduct.smul_tmul]
    | add x y hx hy => rw [map_add, map_add, TensorProduct.tmul_add, hx, hy, map_add]
  refine (AddSubgroup.eq_top_iff' K).2 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact K.zero_mem
  | tmul m n => exact (show n ∈ S from hS ▸ Submodule.mem_top) m
  | add x y hx hy => exact K.add_mem hx hy

omit hA in
/-- **A module that is the tensor product of simple modules is simple** if its ring contains the
operators of both factors and all endomorphisms of the first are scalars. -/
theorem isSimpleModule_of_tensor {D L : Type*} [Ring D] [AddCommGroup L] [Module D L]
    (φ : M ⊗[k] N ≃+ L)
    (hA : ∀ a : A, ∃ Q : D, ∀ (n : N) (m : M), Q • φ (m ⊗ₜ n) = φ ((a • m) ⊗ₜ n))
    (hB : ∀ b : B, ∃ Q : D, ∀ (m : M) (n : N), Q • φ (m ⊗ₜ n) = φ (m ⊗ₜ (b • n))) :
    IsSimpleModule D L := by
  have := IsSimpleModule.nontrivial A M
  have := IsSimpleModule.nontrivial B N
  have : Nontrivial L := φ.symm.toEquiv.nontrivial
  refine (isSimpleModule_iff D L).2 { eq_bot_or_eq_top := fun I => ?_ }
  let K : AddSubgroup (M ⊗[k] N) := I.toAddSubgroup.comap φ.toAddMonoidHom
  have hK (t : M ⊗[k] N) : t ∈ K ↔ φ t ∈ I := Iff.rfl
  refine (eq_bot_or_eq_top_of_smul_mem (B := B) (K := K) hM (fun a t ht => ?_)
    fun b m n h => ?_).imp (fun h => (Submodule.eq_bot_iff I).2 fun x hx => ?_)
      fun h => Submodule.eq_top_iff'.2 fun x => ?_
  · obtain ⟨Q, hQ⟩ := hA a
    have h (t : M ⊗[k] N) : φ (a • t) = Q • φ t := by
      induction t using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul m n => rw [TensorProduct.smul_tmul', hQ]
      | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    rw [hK, h]
    exact I.smul_mem Q ht
  · obtain ⟨Q, hQ⟩ := hB b
    rw [hK, ← hQ]
    exact I.smul_mem Q h
  · have hx' : φ.symm x ∈ K := by rwa [hK, φ.apply_symm_apply]
    rw [h, AddSubgroup.mem_bot] at hx'
    exact (φ.symm.map_eq_zero_iff).1 hx'
  · have hx' : φ.symm x ∈ K := h ▸ AddSubgroup.mem_top _
    rwa [hK, φ.apply_symm_apply] at hx'

end SatakeTheory
