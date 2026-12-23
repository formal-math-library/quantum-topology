/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Irregular.FunctionRep

/-!
# Long products of simple root vectors

The simple root vectors raise the weights.  So long products of them vanish on a representation of
finite dimension, and each function on the group is killed by all long products.

## Main results

* `RootPairing.Base.WeightRep.exists_forall_prod_e_eq_zero`: on representations.
* `HopfAlgebra.TriangularFrame.exists_forall_prod_e_eq_zero`: on functions.
-/

noncomputable section

open RootPairing

universe u v

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {k : Type*}
  [Field k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V] (ρ : WeightRep k b V)

/-- Products of raising operators raise the weight. -/
theorem prod_e_mem {μ : X} {x : V} (hx : x ∈ ρ.wt μ) (w : List b.support) :
    (w.map ρ.e).prod x ∈ ρ.wt (μ + b.rootSum w) := by
  induction w with
  | nil => simpa using hx
  | cons i w ih =>
    rw [rootSum_cons, add_comm (P.root i), ← add_assoc, List.map_cons, List.prod_cons]
    exact ρ.e_mem i _ _ ih

/-- **Long products of raising operators vanish** on a finite-dimensional representation. -/
theorem exists_forall_prod_e_eq_zero [FiniteDimensional k V] :
    ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length → (w.map ρ.e).prod = 0 := by
  classical
  have : Finite {μ // ρ.wt μ ≠ ⊥} := WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_wt
  refine ⟨Nat.card {μ // ρ.wt μ ≠ ⊥}, fun w hw ↦ ρ.hom_ext fun μ x hx ↦ ?_⟩
  by_contra h0
  have hj (j : ℕ) : ρ.wt (μ + b.rootSum (w.drop j)) ≠ ⊥ := fun h ↦ h0 <| by
    have h1 := ρ.prod_e_mem hx (w.drop j)
    rw [h, Submodule.mem_bot] at h1
    rw [← w.take_append_drop j, List.map_append, List.prod_append, Module.End.mul_apply, h1,
      map_zero, LinearMap.zero_apply]
  have hcard := Nat.card_le_card_of_injective
    (fun j : Fin (w.length + 1) ↦ (⟨_, hj j⟩ : {μ // ρ.wt μ ≠ ⊥})) fun i j hij ↦ by
      have h1 := (List.perm_iff_count.2
        (b.count_eq_of_rootSum_eq (add_left_cancel (congrArg Subtype.val hij)))).length_eq
      rw [List.length_drop, List.length_drop] at h1
      omega
  rw [Nat.card_fin] at hcard
  omega

end RootPairing.Base.WeightRep

namespace HopfAlgebra.TriangularFrame

variable {k : Type u} [Field k] [CharZero k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [Module.Free ℤ X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)

/-- **Long products of the simple root vectors kill each function** on the group. -/
theorem exists_forall_prod_e_eq_zero (a : H) :
    ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length → (w.map F.functionRep.e).prod a = 0 := by
  obtain ⟨M, hM⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  obtain ⟨N, hN⟩ := (F.weightRep M).exists_forall_prod_e_eq_zero
  refine ⟨N, fun w hw ↦ ?_⟩
  have key (η : M →ₗ[k] k) (v : M) (w : List b.support) : (w.map F.functionRep.e).prod
      (FDComod.coeffMap M η v) = FDComod.coeffMap M η ((w.map (F.weightRep M).e).prod v) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      exact leftInvariant_coeffMap M η (F.e i) _
  have h : FDComod.coeffSpan M ≤ LinearMap.ker (w.map F.functionRep.e).prod :=
    iSup_le fun η ↦ by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, key, hN w hw, LinearMap.zero_apply, map_zero]
  exact h hM

end HopfAlgebra.TriangularFrame
