/-
Cohomology relative to the empty set.
-/
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Cohomology relative to the empty set

The homomorphism `H^n(X, S; A) → H^n(X; A)` is an isomorphism if `S` is empty.

## Main results

* `AlgebraicTopology.relativeCohomology.forget_injective_of_eq_empty`
* `AlgebraicTopology.relativeCohomology.forget_empty_bijective`
-/

universe u v w

open Set

namespace AlgebraicTopology.relativeCohomology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X : Type u} [TopologicalSpace X] {S : Set X}

/-- **Relative to the empty set.**  The forgetful homomorphism `H^n(X, S; A) → H^n(X; A)` is
injective when `S` is empty. -/
theorem forget_injective_of_eq_empty (hS : S = ∅) (n : ℕ) :
    Function.Injective (forget R X A S n) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [mk_eq_zero_iff]
  have hc' : (φ : singularCochain X A n) ∈ singularCoboundariesB R X A n :=
    (Submodule.Quotient.mk_eq_zero
      ((singularCoboundariesB R X A n).submoduleOf (singularCocyclesB R X A n))).1 hc
  cases n with
  | zero => exact hc'
  | succ m =>
    obtain ⟨ψ, hψ⟩ := hc'
    exact ⟨ψ, mem_relativeCochains_iff_forall.2 fun σ hσ =>
      absurd (hσ (stdSimplex.vertex 0)) (by rw [hS]; exact notMem_empty _), hψ⟩

/-- Relative to the empty set the forgetful homomorphism is bijective. -/
theorem forget_empty_bijective (hS : S = ∅) (n : ℕ) :
    Function.Bijective (forget R X A S n) := by
  refine ⟨forget_injective_of_eq_empty R A hS n, fun c => ?_⟩
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨Submodule.Quotient.mk ⟨φ, ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    absurd (hσ (stdSimplex.vertex 0)) (by rw [hS]; exact notMem_empty _), hφ⟩⟩, rfl⟩

end AlgebraicTopology.relativeCohomology
