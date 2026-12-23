import Canon.Lemmas.PDG.PComplex
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Graded dimension of a finite-dimensional `p`-complex

The graded dimension of a graded vector space is read off any homogeneous basis. Every
finite-dimensional `p`-complex has a homogeneous basis in which `d` is strictly triangular.
-/

universe u v

open DirectSum Module LaurentPolynomial

namespace PComplex

variable {k : Type v} [Field k] {M : Type u} [AddCommGroup M] [Module k M]
  (𝒜 : ℤ → Submodule k M) {δ : ℤ} {p : ℕ} {d : M →ₗ[k] M}

/-- The graded dimension `∑ n, dim (𝒜 n) T ^ n`. -/
noncomputable def gradedDim : ℤ[T;T⁻¹] :=
  ∑ᶠ n : ℤ, (finrank k (𝒜 n) : ℤ) • T n

variable [DirectSum.Decomposition 𝒜]

variable {𝒜} in
/-- The graded dimension counts the members of a homogeneous basis. -/
theorem gradedDim_eq_sum {κ : Type*} [Fintype κ] (b : Basis κ k M) (deg : κ → ℤ)
    (hb : ∀ x, b x ∈ 𝒜 (deg x)) : gradedDim 𝒜 = ∑ x, T (deg x) := by
  classical
  have hcard : ∀ n, finrank k (𝒜 n) = (Finset.univ.filter fun x => deg x = n).card := by
    intro n
    rw [finrank_piece b deg hb n, Fintype.card_subtype]
  rw [gradedDim, finsum_eq_sum_of_support_subset (s := Finset.univ.image deg) _ ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image deg)
      (fun x hx => Finset.mem_image_of_mem deg hx) (fun x => (T (deg x) : ℤ[T;T⁻¹]))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hcard, Nat.cast_smul_eq_nsmul, Finset.sum_congr rfl
      (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const]
  · intro n hn
    simp only [Function.mem_support] at hn
    by_contra h
    refine hn ?_
    rw [hcard, Finset.filter_false_of_mem]
    · simp
    · intro x _ hx
      exact h (by simpa using ⟨x, hx⟩)

/-- A finite-dimensional graded `p`-complex has a homogeneous basis in which `d` is strictly
triangular. -/
theorem exists_triangular_basis [FiniteDimensional k M]
    (hd : ∀ n, ∀ m ∈ 𝒜 n, d m ∈ 𝒜 (n + δ)) (hp : d ^ p = 0) :
    ∃ (b : Basis (Fin (finrank k M)) k M) (deg : Fin (finrank k M) → ℤ),
      (∀ i, b i ∈ 𝒜 (deg i)) ∧ ∀ i, d (b i) ∈ b.flag i.castSucc := by
  classical
  obtain ⟨ι, a, e, v, b, hv, hb⟩ := exists_string_basis 𝒜 hd hp
  have := FiniteDimensional.fintypeBasisIndex b
  let e₀ : Fin (finrank k M) ≃ Σ t, Fin (a t + 1) :=
    (Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm).symm
  let r : Fin (finrank k M) → ℕ := fun i => a (e₀ i).1 - (e₀ i).2
  let E : Fin (finrank k M) ≃ Σ t, Fin (a t + 1) := (Tuple.sort r).trans e₀
  have hmono : Monotone fun i => a (E i).1 - ((E i).2 : ℕ) := Tuple.monotone_sort r
  refine ⟨b.reindex E.symm, fun i => e (E i).1 + ((E i).2 : ℕ) * δ, fun i => ?_, fun i => ?_⟩
  · rw [Basis.reindex_apply, Equiv.symm_symm, hb]
    exact pow_mem hd _ (hv _).1
  · rw [Basis.reindex_apply, Equiv.symm_symm, hb, ← Module.End.mul_apply, ← pow_succ']
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (E i).2.isLt) with h | h
    · rw [h, (hv _).2.2]
      exact zero_mem _
    · have hj : E.symm ⟨(E i).1, ⟨(E i).2 + 1, by omega⟩⟩ < i := by
        by_contra hle
        have := hmono (not_lt.1 hle)
        have he := congrArg (fun x : Σ t, Fin (a t + 1) => a x.1 - (x.2 : ℕ))
          (E.apply_symm_apply ⟨(E i).1, ⟨(E i).2 + 1, by omega⟩⟩)
        simp only at he this
        omega
      have hmem := (b.reindex E.symm).self_mem_flag
        (k := i.castSucc) (Fin.castSucc_lt_castSucc_iff.2 hj)
      rwa [Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hb] at hmem

end PComplex
