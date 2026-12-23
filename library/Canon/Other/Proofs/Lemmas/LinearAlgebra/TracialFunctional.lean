import Mathlib.LinearAlgebra.Trace

/-!
# Tracial functionals on endomorphisms

A linear functional on the endomorphisms of a finite-dimensional vector space that takes one value
on the two products of any two endomorphisms is a multiple of the trace.

## Main results

* `Canon.finrank_mul_eq_trace_mul`
-/

open Module

namespace Canon

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A tracial functional on endomorphisms is the trace times its value at the identity over the
dimension. -/
theorem finrank_mul_eq_trace_mul (φ : Module.End K V →ₗ[K] K)
    (hφ : ∀ f g, φ (f * g) = φ (g * f)) (f : Module.End K V) :
    (finrank K V : K) * φ f = LinearMap.trace K V f * φ 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · simp [Subsingleton.elim f 0, finrank_zero_of_subsingleton]
  let b := Module.finBasis K V
  have : Nonempty (Fin (finrank K V)) := ⟨⟨0, finrank_pos⟩⟩
  let i : Fin (finrank K V) := Classical.arbitrary _
  obtain ⟨k, key⟩ : ∃ k : K, φ = k • LinearMap.trace K V := by
    refine ⟨φ ((b.coord i).smulRight (b i)), ?_⟩
    have hu : ∀ (g : Dual K V) (v : V),
        φ (g.smulRight v) = φ ((b.coord i).smulRight (b i)) * g v := fun g v => by
      have h₁ : ((b.coord i).smulRight v : Module.End K V) * g.smulRight (b i) = g.smulRight v :=
        LinearMap.ext fun x => by simp [Basis.coord_apply]
      have h₂ : (g.smulRight (b i) : Module.End K V) * (b.coord i).smulRight v =
          g v • (b.coord i).smulRight (b i) :=
        LinearMap.ext fun x => by simp [Basis.coord_apply, smul_smul, mul_comm]
      rw [← h₁, hφ, h₂, map_smul, smul_eq_mul, mul_comm]
    refine LinearMap.ext fun g => ?_
    have hg : g = ∑ j, (b.coord j).smulRight (g (b j)) := b.ext fun j => by
      rw [LinearMap.sum_apply, Finset.sum_eq_single j]
      · rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_same, one_smul]
      · intro k _ hk
        rw [LinearMap.smulRight_apply, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_eq_of_ne hk, zero_smul]
      · simp
    rw [hg, LinearMap.smul_apply, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hu, LinearMap.trace_smulRight]
  rw [key]
  simp only [LinearMap.smul_apply, LinearMap.trace_one, smul_eq_mul]
  ring

end Canon
