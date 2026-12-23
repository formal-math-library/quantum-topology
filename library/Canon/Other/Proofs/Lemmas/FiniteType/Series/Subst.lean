import Canon.Other.Proofs.FiniteType.FreeSeries

/-!
# Substitution of homogeneous linear elements into series

When the variables of a non-commutative series are replaced by elements of degree one, the
component of degree `n` of the result is the image of the component of degree `n` of the series.
-/

namespace Canon

open GradedCompletion

variable {R : Type*} [CommSemiring R] {X : Type*} {A : Type*} [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

theorem FreeSeries.component_subst_homogeneous (v : X → gradedCompletion 𝒜)
    (hv : ∀ i, component 0 (v i) = 0) (c : X → A)
    (hc : ∀ i n, component n (v i) = if n = 1 then c i else 0) (Φ : FreeSeries R X) (n : ℕ) :
    component n (FreeSeries.subst v hv Φ) = FreeAlgebra.lift R c (component n Φ) := by
  have key : ∀ (k : ℕ), ∀ a ∈ freeGrading R X k, ∀ m,
      component m (FreeAlgebra.lift R v a) = if m = k then FreeAlgebra.lift R c a else 0 := by
    intro k a ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r => intro m; rw [AlgHom.commutes, AlgHom.commutes, component_algebraMap]
    | add x y i hx hy ihx ihy =>
      intro m
      rw [map_add, map_add, map_add, ihx, ihy]
      split_ifs <;> simp
    | mem_mul m hm i x hx ih =>
      intro j
      rw [map_mul, component_mul, map_mul]
      induction hm using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨l, rfl⟩ := ha
        simp only [FreeAlgebra.lift_ι_apply, hc, ih, ite_mul, zero_mul, mul_ite, mul_zero]
        split_ifs with h
        · subst h
          rw [Finset.sum_eq_single ((1, i) : ℕ × ℕ)]
          · simp
          · intro p hp hne
            split_ifs with h1 h2
            · exact absurd (Prod.ext h2 h1) hne
            all_goals rfl
          · intro h'
            exact absurd (Finset.mem_antidiagonal.mpr (Nat.succ_eq_one_add i).symm) h'
        · refine Finset.sum_eq_zero fun p hp => ?_
          rw [Finset.mem_antidiagonal] at hp
          split_ifs with h1 h2
          · exact absurd (by rw [← hp, h1, h2, Nat.succ_eq_one_add]) h
          all_goals rfl
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [map_add, add_mul, Finset.sum_add_distrib, iha, ihb]
        split_ifs <;> simp
      | smul r a _ iha =>
        simp only [map_smul, Algebra.smul_mul_assoc, ← Finset.smul_sum, iha]
        split_ifs <;> simp
  rw [FreeSeries.subst, component_extend, Finset.sum_eq_single n]
  · rw [key n _ (component_mem n Φ), if_pos rfl]
  · intro k _ hk
    rw [key k _ (component_mem k Φ), if_neg hk.symm]
  · simp

end Canon
