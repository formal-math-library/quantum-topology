/-
Endomorphisms that commute with vector fields across a slice.
-/
import Canon.Lemmas.StatementNotions.GenusOne.SliceConnections

/-!
# Horizontal endomorphisms

An endomorphism of a finite module that commutes with vector fields across a slice vanishes if it
vanishes on the slice.

## Main results

* `StatementNotions.GenusOne.eq_zero_of_slice`
-/

open IsLocalRing Module

namespace StatementNotions.GenusOne

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] {n : ℕ} {y : Fin n → O}

/-- Euler's formula for the vectors of order `k` along a slice. -/
theorem sum_smul_sub_mem_pow_smul_top (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
    (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {k : ℕ} {m : M}
    (hm : m ∈ Ideal.span (Set.range y) ^ k • (⊤ : Submodule O M)) :
    ∑ j, y j • D j m - (k : O) • m ∈ Ideal.span (Set.range y) ^ (k + 1) • (⊤ : Submodule O M) := by
  induction hm using Submodule.smul_induction_on' with
  | smul a ha m _ =>
    have h : ∑ j, y j • D j (a • m) - (k : O) • a • m =
        (∑ j, y j * ξ j a - k * a) • m + ∑ j, (y j * a) • D j m := by
      simp only [hD, smul_add, smul_smul, Finset.sum_add_distrib, sub_smul, Finset.sum_smul]
      abel
    rw [h]
    refine add_mem (Submodule.smul_mem_smul (sum_mul_sub_mem_pow ξ hξ ha) trivial)
      (sum_mem fun j _ => Submodule.smul_mem_smul ?_ trivial)
    exact pow_succ' (Ideal.span (Set.range y)) k ▸
      Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) ha
  | add m _ m' _ h h' =>
    convert add_mem h h' using 1
    simp only [map_add, smul_add, Finset.sum_add_distrib]
    abel

/-- **Horizontal endomorphisms that vanish on a slice** vanish. -/
theorem eq_zero_of_slice [IsLocalRing O] [IsNoetherianRing O] [Algebra ℚ O] [Module.Finite O M]
    (hy : ∀ j, y j ∈ maximalIdeal O) (ξ : Fin n → Derivation ℤ O O)
    (hξ : ∀ i j, ξ i (y j) = if i = j then 1 else 0) (D : Fin n → M →+ M)
    (hD : ∀ i (r : O) (m : M), D i (r • m) = ξ i r • m + r • D i m) {T : M →ₗ[O] M}
    (hT : ∀ i m, D i (T m) = T (D i m))
    (h : ∀ m, T m ∈ Ideal.span (Set.range y) • (⊤ : Submodule O M)) : T = 0 := by
  set I := Ideal.span (Set.range y)
  have key (k : ℕ) : ∀ m, T m ∈ I ^ (k + 1) • (⊤ : Submodule O M) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro m
      have h1 := sum_smul_sub_mem_pow_smul_top ξ hξ D hD (ih m)
      have h2 : ∑ j, y j • D j (T m) ∈ I ^ (k + 1 + 1) • (⊤ : Submodule O M) :=
        sum_mem fun j _ => by
          rw [hT, pow_succ', Submodule.mul_smul]
          exact Submodule.smul_mem_smul (Ideal.subset_span ⟨j, rfl⟩) (ih _)
      have h3 := Submodule.smul_mem _ (algebraMap ℚ O ((k + 1 : ℕ) : ℚ)⁻¹)
        ((Submodule.sub_mem_iff_right _ h2).1 h1)
      rwa [smul_smul, ← map_natCast (algebraMap ℚ O), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero), map_one, one_smul] at h3
  refine LinearMap.ext fun m => ?_
  have h1 : T m ∈ ⨅ k : ℕ, I ^ k • (⊤ : Submodule O M) := (Submodule.mem_iInf _).2 fun k => by
    cases k with
    | zero => simp
    | succ k => exact key k m
  rwa [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I fun h => (maximalIdeal.isMaximal O).ne_top
    (top_le_iff.1 (h ▸ Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)))] at h1

end StatementNotions.GenusOne
