/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Derivation.Basic

/-!
# Stable submodules of a constant family

Let `d` be derivations of an algebra `R` over a field `k` with only `R` as a non-zero stable ideal
and only the scalars as common constants, as on a connected group. A submodule of `R ⊗ M` stable
under the derivations acting on the first factor is `R ⊗ N` for a subspace `N` of `M`. So a
D-submodule of the pull-back of a module along the projection from a connected group is pulled
back, and a D-submodule of an equivariant module is equivariant.

## Main results

* `SatakeCategory.eq_baseChange_of_stable`.
* `SatakeCategory.eq_baseChange_of_derivation_mem`: the same for all derivations of a smooth domain
  with a rational point.
-/

open TensorProduct

namespace SatakeCategory

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R] {ι : Type*} {d : ι → Derivation k R R}

section

variable (hsimple : ∀ I : Ideal R, I ≠ ⊥ → (∀ i, ∀ a ∈ I, d i a ∈ I) → I = ⊤)
  (hconst : ∀ a : R, (∀ i, d i a = 0) → ∃ c : k, algebraMap k R c = a)
include hsimple hconst

/-- A stable submodule of a free module that has no non-zero constant vector is zero. -/
theorem eq_bot_of_stable_finsupp {κ : Type*} (S : Submodule R (κ →₀ R))
    (hS : ∀ i, ∀ x ∈ S, Finsupp.mapRange (d i) (map_zero _) x ∈ S)
    (h0 : ∀ c : κ →₀ k, Finsupp.mapRange (algebraMap k R) (map_zero _) c ∈ S → c = 0) :
    S = ⊥ := by
  suffices h : ∀ (n : ℕ), ∀ x ∈ S, x.support.card ≤ n → x = 0 from
    (Submodule.eq_bot_iff _).2 fun x hx => h _ x hx le_rfl
  classical
  intro n
  induction n with
  | zero => exact fun x _ hx => Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (by omega))
  | succ n ih =>
    intro x hx hcard
    by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.2 hne
    let T : Submodule R (κ →₀ R) := S ⊓ Finsupp.supported R R (x.support : Set κ)
    let I : Ideal R := T.map (Finsupp.lapply j)
    have hI : I = ⊤ := by
      refine hsimple I (fun h => Finsupp.mem_support_iff.1 hj ?_) fun i a ha => ?_
      · exact (Submodule.mem_bot R).1 (h ▸ Submodule.mem_map_of_mem (f := Finsupp.lapply j)
          (show x ∈ T from ⟨hx, Finsupp.mem_supported_support R x⟩))
      · obtain ⟨y, ⟨hy, hys⟩, rfl⟩ := ha
        refine ⟨_, ⟨hS i y hy, ?_⟩, Finsupp.mapRange_apply (hf := map_zero (d i))⟩
        exact ((Finset.coe_subset.2 Finsupp.support_mapRange).trans hys)
    obtain ⟨y, ⟨hy, hys⟩, hy1⟩ : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    replace hy1 : y j = 1 := hy1
    have hyd : ∀ i, Finsupp.mapRange (d i) (map_zero _) y = 0 := fun i => by
      refine ih _ (hS i y hy) ?_
      have hsub : (Finsupp.mapRange (d i) (map_zero _) y).support ⊆ x.support.erase j :=
        Finset.subset_erase.2 ⟨Finsupp.support_mapRange.trans (Finset.coe_subset.1 hys), by
          rw [Finsupp.notMem_support_iff, Finsupp.mapRange_apply, hy1, (d i).map_one_eq_zero]⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hj] at this
      omega
    choose c hc using fun l => hconst (y l) fun i => by
      simpa using DFunLike.congr_fun (hyd i) l
    have hc0 : ∀ l ∉ y.support, c l = 0 := fun l hl =>
      have : Nontrivial R := nontrivial_of_ne _ _ (Finsupp.mem_support_iff.1 hj)
      (algebraMap k R).injective (by rw [hc, Finsupp.notMem_support_iff.1 hl, map_zero])
    let c' : κ →₀ k := Finsupp.onFinset y.support c fun l hl => by
      by_contra h
      exact hl (hc0 l h)
    have hc' : Finsupp.mapRange (algebraMap k R) (map_zero _) c' = y :=
      Finsupp.ext fun l => by simp [c', hc]
    have hzero : y = 0 := by rw [← hc', h0 c' (hc'.symm ▸ hy)]; simp
    refine Finsupp.mem_support_iff.1 hj ?_
    rw [← one_mul (x j), ← hy1, hzero, Finsupp.zero_apply, zero_mul]

/-- A stable submodule of `R ⊗ M` is extended from a subspace of `M`. -/
theorem eq_baseChange_of_stable {M : Type*} [AddCommGroup M] [Module k M]
    (P : Submodule R (R ⊗[k] M))
    (hP : ∀ i, ∀ z ∈ P, (d i).toLinearMap.rTensor M z ∈ P) :
    P = ((P.restrictScalars k).comap (TensorProduct.mk k R M 1)).baseChange R := by
  set N := (P.restrictScalars k).comap (TensorProduct.mk k R M 1) with hN
  have hle : N.baseChange R ≤ P := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact hm
  refine le_antisymm ?_ hle
  let π := N.mkQ.baseChange R
  have hker : LinearMap.ker π ≤ N.baseChange R := fun z hz => by
    obtain ⟨w, rfl⟩ :=
      (lTensor_exact R (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective z).1 hz
    clear hz
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simpa using Submodule.tmul_mem_baseChange_of_mem a m.2
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hπd : ∀ i z, π ((d i).toLinearMap.rTensor M z) =
      (d i).toLinearMap.rTensor (M ⧸ N) (π z) := fun i z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => simp [π]
    | add x y hx hy => simp only [map_add, hx, hy]
  let b := Module.Basis.ofVectorSpace k (M ⧸ N)
  let e := (b.baseChange R).repr
  have hed : ∀ i z, e ((d i).toLinearMap.rTensor (M ⧸ N) z) =
      Finsupp.mapRange (d i) (map_zero _) (e z) := fun i z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a m => ext l; simp [e, Algebra.smul_def, Derivation.leibniz]
    | add x y hx hy => simp only [map_add, hx, hy, Finsupp.mapRange_add (map_add (d i))]
  have hbot : (P.map π).map e.toLinearMap = ⊥ := by
    refine eq_bot_of_stable_finsupp hsimple hconst _ ?_ fun c hc => ?_
    · rintro i _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hP i z hz, rfl⟩, by simp [hπd, hed]⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzc⟩ := hc
      obtain ⟨m, hm⟩ := N.mkQ_surjective (b.repr.symm c)
      have hz' : π z = π (1 ⊗ₜ m) := e.injective <| hzc.trans <| by
        ext l
        simp [π, e, hm, Algebra.smul_def]
      have h1 : (1 : R) ⊗ₜ[k] m ∈ P := by
        have hd : z - 1 ⊗ₜ m ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hz', sub_self]
        simpa using sub_mem hz (hle (hker hd))
      have : N.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero N).2 h1
      rw [hm] at this
      simpa using congrArg b.repr this
  intro z hz
  refine hker (LinearMap.mem_ker.2 (e.injective ?_))
  rw [map_zero]
  exact (Submodule.mem_bot R).1 (hbot ▸ ⟨π z, Submodule.mem_map_of_mem hz, rfl⟩)

end

section Smooth

universe u v

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [IsDomain R]

/-- On a smooth domain with a rational point only the scalars are killed by all derivations. -/
theorem exists_algebraMap_eq_of_derivation_eq_zero (ε : R →ₐ[k] k) {f : R}
    (hf : ∀ D : Derivation k R R, D f = 0) : ∃ c : k, algebraMap k R c = f := by
  refine ⟨ε f, (sub_eq_zero.1 ?_).symm⟩
  by_contra hg
  have h := eq_top_of_derivation_mem (k := k) (Ideal.span {f - algebraMap k R (ε f)})
    (mt Ideal.span_singleton_eq_bot.1 hg) fun D a ha => ?_
  · have h1 := ((Ideal.span_singleton_eq_top.1 h).map ε).ne_zero
    simp at h1
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    refine Ideal.mem_span_singleton'.2 ⟨D b, ?_⟩
    simp [D.leibniz, hf, mul_comm]

/-- A submodule of `R ⊗ M` stable under all derivations of a smooth domain with a rational point
is extended from a subspace of `M`. -/
theorem eq_baseChange_of_derivation_mem (ε : R →ₐ[k] k) {M : Type v} [AddCommGroup M]
    [Module k M] (P : Submodule R (R ⊗[k] M))
    (hP : ∀ D : Derivation k R R, ∀ z ∈ P, D.toLinearMap.rTensor M z ∈ P) :
    P = ((P.restrictScalars k).comap (TensorProduct.mk k R M 1)).baseChange R :=
  eq_baseChange_of_stable (d := fun D : Derivation k R R => D)
    (fun I hI hst => eq_top_of_derivation_mem I hI hst)
    (fun _ ha => exists_algebraMap_eq_of_derivation_eq_zero ε ha) P hP

end Smooth

end SatakeCategory
