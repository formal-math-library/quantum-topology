/-
Characters of comodules and their restrictions to a torus.
-/
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.LinearAlgebra.Trace

/-!
# Characters

The character of a finite-dimensional comodule is the function on the group that takes a point to
the trace of its action. Its restriction to a torus lists the weights with multiplicities. If
each of a family of comodules has a top weight, distinct for distinct members, then the
restricted characters are linearly independent: this is the argument of Zhu's Lemma 5.3.17.

## Main results

* `SatakeCategory.apply_character`: the value of the character at a linear form.
* `SatakeCategory.coeff_map_character`: the restriction of a character to a torus.
* `SatakeCategory.linearIndependent_map_character`: independence from top weights.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra

universe u v w

namespace SatakeCategory

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Bialgebra k H]

/-- The character of a comodule: the sum of its diagonal matrix coefficients. -/
def character (M : FDComod k H) : H :=
  ∑ i, FDComod.coeffMap M ((Module.finBasis k M).coord i) (Module.finBasis k M i)

/-- A linear form takes on the character the trace of its action. -/
theorem apply_character (M : FDComod k H) (ψ : H →ₗ[k] k) :
    ψ (character M) = LinearMap.trace k M (FDComod.act ψ M) := by
  classical
  rw [character, map_sum, LinearMap.trace_eq_matrix_trace k (Module.finBasis k M),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← FDComod.apply_act, Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- Restricted to a torus, a character has at each weight the dimension of the weight space. -/
theorem coeff_map_character {X : Type w} [AddCommMonoid X] (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (M : FDComod k H) (χ : X) :
    (φ (character M)).coeff χ = (Module.finrank k (FDComod.weightSpace φ M χ) : k) := by
  classical
  refine (apply_character M (FDComod.weightFunctional φ χ)).trans (LinearMap.IsProj.trace ?_)
  exact ⟨FDComod.act_weightFunctional_mem φ M χ, fun v hv => by
    rw [FDComod.act_weightFunctional_eq φ M hv, if_pos rfl]⟩

/-- Comodules with distinct top weights have linearly independent restricted characters. -/
theorem linearIndependent_map_character [CharZero k] {X : Type w} [AddCommMonoid X]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) {ι : Type*} (L : ι → FDComod k H) (μ : ι → X)
    (hμ : Function.Injective μ) (r : X → X → Prop) [IsPartialOrder X r]
    (htop : ∀ j, FDComod.weightSpace φ (L j) (μ j) ≠ ⊥)
    (hle : ∀ j χ, FDComod.weightSpace φ (L j) χ ≠ ⊥ → r χ (μ j)) :
    LinearIndependent k fun j => φ (character (L j)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨i₀, hi₀, hci₀⟩ := hcon
  let t : Finset ι := s.filter fun i => c i ≠ 0
  have ht : ∀ i ∈ t, i ∈ s ∧ c i ≠ 0 := fun i hi => Finset.mem_filter.1 hi
  have htne : t.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, hci₀⟩⟩
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ t, ∀ i ∈ t, r (μ m) (μ i) → μ i = μ m := by
    let inst : PartialOrder X :=
      { le := r
        le_refl := fun a => refl_of r a
        le_trans := fun a b c => trans_of r
        le_antisymm := fun a b => antisymm_of r }
    obtain ⟨x, hx, hxmax⟩ := (t.image μ).exists_maximal (htne.image μ)
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨m, hm, fun i hi h => le_antisymm (hxmax (Finset.mem_image_of_mem μ hi) h) h⟩
  have h := congrArg (fun f : AddMonoidAlgebra k X => f.coeff (μ m)) hs
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, coeff_map_character, smul_eq_mul,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single m] at h
  · refine (ht m hm).2 ((mul_eq_zero.1 h).resolve_right ?_)
    rw [Nat.cast_eq_zero, Submodule.finrank_eq_zero]
    exact htop m
  · intro i his him
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · rw [show FDComod.weightSpace φ (L i) (μ m) = ⊥ from by
        by_contra hw
        exact him (hμ (hmax i (Finset.mem_filter.2 ⟨his, hci⟩) (hle i _ hw)))]
      simp
  · exact fun hms => absurd (ht m hm).1 hms

end SatakeCategory
