import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Arrows
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Eigenvalues
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Localization.Module

/-!
# Tensors with independent coefficients

Let `A` be a field that contains a ring `R`, and `M` a module over `R`.

## Main results

* `WebsterWilliamson.exists_smul_eq_zero_of_sum_tmul`: if a sum of tensors `b s ⊗ x s` is zero and
  the elements `b s` of `A` are linearly independent over `R`, then the `x s` are torsion elements.
* `WebsterWilliamson.exists_linearIndependent_sum_tmul`: if `R` is a principal ideal ring, then
  every element of `A ⊗ M` is such a sum.
-/

open TensorProduct

namespace WebsterWilliamson

variable {R A : Type} [CommRing R] [CommRing A] [Fact (IsField A)] [Algebra R A] [FaithfulSMul R A]
  {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} {b : Fin n → A}

/-- Tensors with independent coefficients are independent up to torsion. -/
theorem exists_smul_eq_zero_of_sum_tmul (hb : LinearIndependent R b) {x : Fin n → M}
    (h : ∑ s, b s ⊗ₜ[R] x s = 0) (s : Fin n) : ∃ r : R, r ≠ 0 ∧ r • x s = 0 := by
  let : Field A := (Fact.out : IsField A).toField
  have := IsDomain.of_faithfulSMul R A
  let K := FractionRing R
  let : Algebra K A := FractionRing.liftAlgebra R A
  have hb := (LinearIndependent.iff_fractionRing R K).1 hb
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (Finsupp.lapply s ∘ₗ (hb.repr : _ →ₗ[K] _))
  have hg' (t) : g (b t) = if t = s then 1 else 0 := by
    have := congr($hg ⟨b t, Submodule.subset_span ⟨t, rfl⟩⟩)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    refine this.trans ?_
    change hb.repr _ s = _
    rw [hb.repr_eq_single t _ rfl, Finsupp.single_apply]
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have h₁ := congrArg ((g.restrictScalars R).rTensor M) h
  rw [map_sum, map_zero, Finset.sum_eq_single s] at h₁
  · refine exists_smul_eq_zero_of_tmul_eq_zero (K := K) ?_
    rw [← h₁, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, hg', if_pos rfl]
  · intro t _ ht
    rw [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, hg', if_neg ht, zero_tmul]
  · exact fun h ↦ (h (Finset.mem_univ s)).elim

/-- Each tensor is a sum of tensors with independent coefficients. -/
theorem exists_linearIndependent_sum_tmul [IsPrincipalIdealRing R] (t : A ⊗[R] M) :
    ∃ (n : ℕ) (b : Fin n → A) (x : Fin n → M), LinearIndependent R b ∧ ∑ s, b s ⊗ₜ x s = t := by
  classical
  let : Field A := (Fact.out : IsField A).toField
  have := IsDomain.of_faithfulSMul R A
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  let N := Submodule.span R (S.image Prod.fst : Set A)
  have : Module.Finite R N := .span_finset R _
  have hS (i : S) : i.1.1 ∈ N := Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image_of_mem _ i.2))
  let b := Module.finBasis R N
  refine ⟨_, fun j ↦ b j, fun j ↦ ∑ i : S, b.repr ⟨i.1.1, hS i⟩ j • i.1.2,
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N), ?_⟩
  simp_rw [tmul_sum]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort S fun i ↦ i.1 ⊗ₜ[R] i.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← smul_tmul]
  rw [← sum_tmul]
  congr 1
  exact (map_sum N.subtype _ _).symm.trans (congrArg N.subtype (b.sum_repr ⟨i.1.1, hS i⟩))

end WebsterWilliamson
