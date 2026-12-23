/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Contractions over dual families do not depend on the families

Let `p : X →ₗ Y →ₗ k` be a pairing of two modules.  A *dual pair* of families `b : ι → X`,
`b' : ι → Y` is one in which every vector `x` is `∑ i, p x (b' i) • b i` and every covector `y` is
`∑ i, p (b i) y • b' i` (a basis and its dual basis, for a perfect pairing).  If `F` is a function
of one vector and one covector for every member `t` of a finite set, linear in each of them,
then the sum of `F (b ∘ s) (b' ∘ s)` over all choices `s` of an index for every `t` is the same
for all dual pairs: it is the contraction of `F` along the pairings.

This is the basis independence of the partition function of a tensor network, used for state
sums on triangulated manifolds.
-/

open scoped BigOperators

namespace TensorNetwork

variable {k : Type*} [CommRing k]

/-- A dual pair of families for the pairing `p`: every vector and every covector is expanded in
the families, with coefficients given by the pairing. -/
def IsDualPair {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {ι : Type*} [Fintype ι] (p : X →ₗ[k] Y →ₗ[k] k) (b : ι → X) (b' : ι → Y) : Prop :=
  (∀ x : X, ∑ i, p x (b' i) • b i = x) ∧ ∀ y : Y, ∑ i, p (b i) y • b' i = y

/-- If a pairing has a dual pair of families, every finite basis of the vectors has a dual family
of covectors: pairing a vector with its `j`-th member gives the `j`-th coordinate, and the basis
with its dual family is again a dual pair. -/
theorem IsDualPair.exists_dual_of_basis {X Y : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] {ι : Type*} [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k} {B : ι → X}
    {B' : ι → Y} (h : IsDualPair p B B') {κ : Type*} [Fintype κ] (b : Module.Basis κ k X) :
    ∃ b' : κ → Y, IsDualPair p b b' ∧ ∀ x j, p x (b' j) = b.repr x j := by
  have key : ∀ x j, p x (∑ i, b.repr (B i) j • B' i) = b.repr x j := by
    intro x j
    conv_rhs => rw [← h.1 x]
    simp only [map_sum, map_smul, smul_eq_mul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨fun j => ∑ i, b.repr (B i) j • B' i, ⟨fun x => ?_, fun y => ?_⟩, key⟩
  · simp only [key]
    exact b.sum_repr x
  · have hx : ∀ x, p x (∑ j, p (b j) y • ∑ i, b.repr (B i) j • B' i) = p x y := by
      intro x
      rw [map_sum]
      simp only [map_smul, key, smul_eq_mul]
      conv_rhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [← h.2 (∑ j, p (b j) y • ∑ i, b.repr (B i) j • B' i)]
    simp only [hx]
    exact h.2 y

variable {T : Type*} [Fintype T] [DecidableEq T] {X Y : T → Type*}
  [∀ t, AddCommGroup (X t)] [∀ t, Module k (X t)] [∀ t, AddCommGroup (Y t)] [∀ t, Module k (Y t)]

/-- The contraction of a function that is multilinear in one vector and one covector for every
`t` does not depend on the dual pair of families in which it is computed. -/
theorem sum_dualPair_eq (p : ∀ t, X t →ₗ[k] Y t →ₗ[k] k)
    (F : MultilinearMap k X (MultilinearMap k Y k))
    {ι ι' : T → Type*} [∀ t, Fintype (ι t)] [∀ t, Fintype (ι' t)]
    (b : ∀ t, ι t → X t) (b' : ∀ t, ι t → Y t) (c : ∀ t, ι' t → X t) (c' : ∀ t, ι' t → Y t)
    (hb : ∀ t, IsDualPair (p t) (b t) (b' t)) (hc : ∀ t, IsDualPair (p t) (c t) (c' t)) :
    ∑ s : ∀ t, ι t, F (fun t => b t (s t)) (fun t => b' t (s t)) =
      ∑ m : ∀ t, ι' t, F (fun t => c t (m t)) (fun t => c' t (m t)) := by
  classical
  have h1 : ∀ s : ∀ t, ι t, F (fun t => b t (s t)) =
      ∑ m : ∀ t, ι' t, (∏ t, p t (b t (s t)) (c' t (m t))) • F (fun t => c t (m t)) := by
    intro s
    have : (fun t => b t (s t)) = fun t => ∑ j, p t (b t (s t)) (c' t j) • c t j :=
      funext fun t => ((hc t).1 (b t (s t))).symm
    rw [this, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun m _ => MultilinearMap.map_smul_univ _ _ _
  have h2 : ∀ m : ∀ t, ι' t, (fun t => c' t (m t)) =
      fun t => ∑ j, p t (b t j) (c' t (m t)) • b' t j :=
    fun m => funext fun t => ((hb t).2 (c' t (m t))).symm
  calc ∑ s : ∀ t, ι t, F (fun t => b t (s t)) (fun t => b' t (s t))
      = ∑ s : ∀ t, ι t, ∑ m : ∀ t, ι' t, (∏ t, p t (b t (s t)) (c' t (m t))) *
          F (fun t => c t (m t)) (fun t => b' t (s t)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [h1 s, _root_.sum_apply]
        exact Finset.sum_congr rfl fun m _ => by
          rw [_root_.smul_apply, smul_eq_mul]
    _ = ∑ m : ∀ t, ι' t, ∑ s : ∀ t, ι t, (∏ t, p t (b t (s t)) (c' t (m t))) *
          F (fun t => c t (m t)) (fun t => b' t (s t)) := Finset.sum_comm
    _ = ∑ m : ∀ t, ι' t, F (fun t => c t (m t)) (fun t => c' t (m t)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [h2 m, MultilinearMap.map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [MultilinearMap.map_smul_univ, smul_eq_mul]

end TensorNetwork
