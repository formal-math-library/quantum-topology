/-
Supports of straightened chains: convex sets and horoballs.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Descent

/-!
# Straightening inside convex sets

Straightening and its homotopy keep the chains of a geodesically convex set, such as a horoball,
inside it, so that on a quotient they respect the chains of a cusp.

## Main results

* `Manifold3.Straighten.range_straighten_subset`, `Manifold3.Straighten.homotopy_mem`:
  straightening and the homotopy stay in convex sets.
* `Manifold3.Straighten.straightenBase_mem`, `Manifold3.Straighten.homotopyBase_mem`: on
  the quotient they preserve the chains of a set that lifts into a convex set.
-/

open Set Finsupp Hyperbolic SingularSubdivision

noncomputable section

namespace Manifold3.Straighten

variable {n : ℕ}

variable {K : Set UpperHalfSpace}

/-- The straightening of a simplex in a convex set lies in it. -/
theorem range_straighten_subset (hK : IsStraightConvex K) {σ : C(Splx n, UpperHalfSpace)}
    (hσ : range σ ⊆ K) : range (straighten σ) ⊆ K :=
  range_subset_iff.2 fun t => hK _ (fun _ => hσ (mem_range_self _)) t

/-- A cone inside a convex set. -/
theorem range_cone_subset (hK : IsStraightConvex K) {b : UpperHalfSpace} (hb : b ∈ K)
    {σ : C(Splx n, UpperHalfSpace)} (hσ : range σ ⊆ K) : range (cone b σ) ⊆ K := by
  rintro _ ⟨t, rfl⟩
  rw [cone_apply]
  exact hK _ (fun i => by fin_cases i <;> [exact hb; exact hσ (mem_range_self _)]) _

/-- The chains of the simplices in a set. -/
def chainsIn {X : Type*} [TopologicalSpace X] (A : Set X) (n : ℕ) : Submodule ℤ (SChain X n) :=
  supported ℤ ℤ {σ | range σ ⊆ A}

/-- A linear map sends chains in a set to a submodule if it sends their simplices there. -/
theorem map_mem_of_mem_chainsIn {X : Type*} [TopologicalSpace X] {A : Set X}
    {M : Type*} [AddCommGroup M] {T : SChain X n →ₗ[ℤ] M} {N : Submodule ℤ M}
    (h : ∀ σ : C(Splx n, X), range σ ⊆ A → T (single σ 1) ∈ N) {c : SChain X n}
    (hc : c ∈ chainsIn A n) : T c ∈ N := by
  have hsub : chainsIn A n ≤ N.comap T := by
    rw [chainsIn, supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  exact hsub hc

/-- A simplex in a set is a chain in it. -/
theorem single_mem_chainsIn {X : Type*} [TopologicalSpace X] {A : Set X} {σ : C(Splx n, X)}
    (h : range σ ⊆ A) (a : ℤ) : single σ a ∈ chainsIn A n :=
  single_mem_supported ℤ a h

/-- The homotopy keeps the chains of a convex set. -/
theorem homotopy_mem (hK : IsStraightConvex K) :
    ∀ {n : ℕ} {c : SChain UpperHalfSpace n}, c ∈ chainsIn K n →
      homotopy n c ∈ chainsIn K (n + 1)
  | 0, c, _ => by simp [homotopy]
  | n + 1, c, hc => by
    refine map_mem_of_mem_chainsIn (fun σ hσ => ?_) hc
    rw [homotopy_single]
    refine map_mem_of_mem_chainsIn (fun τ hτ => ?_) (Submodule.sub_mem _ (Submodule.sub_mem _
      (single_mem_chainsIn (range_straighten_subset hK hσ) 1) (single_mem_chainsIn hσ 1))
      (homotopy_mem hK ?_))
    · rw [coneChain_single]
      exact single_mem_chainsIn (range_cone_subset hK (hσ (mem_range_self _)) hτ) 1
    · rw [sbdry_single]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (single_mem_chainsIn (range_comp_subset hσ _) 1)

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {A : Set X}

/-- Straightening on the quotient preserves the chains of a set whose simplices lift into a
convex set over it. -/
theorem straightenBase_mem (hA : ∀ σ : C(Splx n, X), range σ ⊆ A →
      ∃ K, IsStraightConvex K ∧ MapsTo S.proj K A ∧
        ∃ F : C(Splx n, UpperHalfSpace), range F ⊆ K ∧ (projMap S).comp F = σ)
    {c : SChain X n} (hc : c ∈ chainsIn A n) : straightenBase S n c ∈ chainsIn A n := by
  refine map_mem_of_mem_chainsIn (fun σ hσ => ?_) hc
  obtain ⟨K, hK, hKA, F, hF, rfl⟩ := hA σ hσ
  rw [straightenBase_single]
  exact single_mem_chainsIn (range_subset_iff.2 fun t =>
    hKA (range_straighten_subset hK hF (mem_range_self t))) 1

/-- The homotopy on the quotient preserves the chains of a set whose simplices lift into a convex
set over it. -/
theorem homotopyBase_mem (hA : ∀ σ : C(Splx n, X), range σ ⊆ A →
      ∃ K, IsStraightConvex K ∧ MapsTo S.proj K A ∧
        ∃ F : C(Splx n, UpperHalfSpace), range F ⊆ K ∧ (projMap S).comp F = σ)
    {c : SChain X n} (hc : c ∈ chainsIn A n) : homotopyBase S n c ∈ chainsIn A (n + 1) := by
  refine map_mem_of_mem_chainsIn (fun σ hσ => ?_) hc
  obtain ⟨K, hK, hKA, F, hF, rfl⟩ := hA σ hσ
  rw [← push_single, homotopyBase_push]
  refine map_mem_of_mem_chainsIn (fun τ hτ => ?_) (homotopy_mem hK (single_mem_chainsIn hF 1))
  rw [push_single]
  exact single_mem_chainsIn (range_subset_iff.2 fun t => hKA (hτ (mem_range_self t))) 1

end Manifold3.Straighten
