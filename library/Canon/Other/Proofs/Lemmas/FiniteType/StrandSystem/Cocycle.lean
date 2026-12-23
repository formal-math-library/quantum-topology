import Canon.Other.Proofs.Lemmas.FiniteType.Associator.MergeExactness
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.LinearPart
import Canon.Other.Proofs.Lemmas.FiniteType.StrandSystem.Resolution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Cocycles on three strands are coboundaries of symmetric elements

In a strand system an element on three strands that every deletion kills, whose coboundary
vanishes and whose cyclic sum vanishes is the coboundary of an element on two strands: its
primitive components are functions on surjections onto three ordered blocks, and merging adjacent
blocks is exact there. If it is skew, or satisfies the linearised hexagon equation, that element
may be taken symmetric.

## Main results

* `exists_coboundary`: the theorem for a skew element.
* `exists_coboundary_of_hexagon`: the theorem for a solution of the linearised hexagon equation.
-/

noncomputable section

namespace Canon.FiniteType.StrandSystem

open Finset Multilinear

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ m, AddCommGroup (V m)] [∀ m, Module k (V m)]
  (S : StrandSystem k V) {a b m M : ℕ}

variable [CharZero k]

omit [CharZero k] in
/-- The component along a map onto a proper subset of the strands vanishes when every deletion
does. -/
theorem linearPart_pull_eq_zero {φ : V 3}
    (hε : ∀ i : Fin 3, S.delete i φ = 0) {p : Fin m → Fin 3} (hp : ¬Function.Surjective p) :
    S.linearPart M (S.pull p φ) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 hp
  have hj' : ∀ i, p i ≠ j := fun i e => hj ⟨i, e⟩
  choose p' hp' using fun i => Fin.exists_succAbove_eq (hj' i)
  rw [show p = j.succAbove ∘ p' from funext fun i => (hp' i).symm, ← S.pull_pull,
    show S.pull j.succAbove φ = 0 from hε j, map_zero, map_zero]

/-- The component of a bare extension along a map leaving the extended strands vanishes. -/
theorem linearPart_pull_extend (ι : Fin a ↪ Fin b) {q : Fin m → Fin b} {i : Fin m}
    (hi : ∀ s, ι s ≠ q i) (x : V a) :
    S.linearPart M (S.pull q (S.extend ι x)) = 0 := by
  rw [pull, extend, S.subst_subst]
  refine S.linearPart_subst_eq_zero _ (i := i) ?_ x
  simpa using fun s => hi s

/-- The coboundary of blocks on two strands, summed with weights `h`, gives the blocks on three
strands weighted by the differences of merges. -/
theorem coboundary_blocks (hM : 3 * S.degree ≤ M)
    (g : (Fin m → Fin 3) → V m)
    (h : (Fin m → Fin 2) → V m)
    (hg : ∀ p, ¬Function.Surjective p → g p = 0) (hh : ∀ r, ¬Function.Surjective r → h r = 0)
    (hmem : ∀ r, ∃ y, S.linearPart M y = h r)
    (heq : ∀ p : Fin m → Fin 3, Function.Surjective p →
      g p = -h (Fin.predAbove 0 ∘ p) + h (Fin.predAbove 1 ∘ p))
    {ψ : V 2}
    (hψ : ψ = ∑ r : Fin m → Fin 2, S.subst (blocks r) (h r)) :
    S.extend (Fin.succEmb 2) ψ + S.double 1 ψ - S.double 0 ψ
        - S.extend Fin.castSuccEmb ψ =
      ∑ p : Fin m → Fin 3, S.subst (blocks p) (g p) := by
  subst hψ
  let B : (Fin m → Fin 3) → V m →ₗ[k]
      V 3 := fun p => S.subst (blocks p)
  have hdouble : ∀ i : Fin 2, S.double i (∑ r : Fin m → Fin 2, S.subst (blocks r) (h r)) =
      ∑ p : Fin m → Fin 3, B p (h (i.predAbove ∘ p)) := by
    intro i
    rw [map_sum, ← Finset.sum_fiberwise (s := univ) (g := fun p : Fin m → Fin 3 => i.predAbove ∘ p)]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨y, hy⟩ := hmem r
    rw [← hy, double, S.pull_blocks_linearPart hM (by omega)]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2, ← hy]
  have hext : ∀ (ι : Fin 2 ↪ Fin 3) (i : Fin 2) (c : Fin 3), (∀ t, i.predAbove (ι t) = t) →
      (∀ t, ι t ≠ c) → (∀ s, s ≠ c → ι (i.predAbove s) = s) →
      S.extend ι (∑ r : Fin m → Fin 2, S.subst (blocks r) (h r)) =
        ∑ p : Fin m → Fin 3, B p (if ∀ j, p j ≠ c then h (i.predAbove ∘ p) else 0) := by
    intro ι i c h1 h2 h3
    simp only [apply_ite, map_zero]
    rw [← Finset.sum_filter, map_sum]
    refine Finset.sum_bij' (fun r _ => ι ∘ r) (fun p _ => i.predAbove ∘ p) ?_ ?_ ?_ ?_ ?_
    · exact fun r _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => h2 (r j)⟩
    · exact fun p _ => Finset.mem_univ _
    · exact fun r _ => funext fun j => h1 (r j)
    · exact fun p hp => funext fun j => h3 _ ((Finset.mem_filter.1 hp).2 j)
    · intro r _
      rw [show i.predAbove ∘ ι ∘ r = r from funext fun j => h1 (r j), S.extend_blocks]
  rw [hdouble, hdouble, hext (Fin.succEmb 2) 0 0 (by decide) (by decide) (by decide),
    hext Fin.castSuccEmb 1 2 (by decide) (by decide) (by decide)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← map_add, ← map_sub]
  refine Finset.sum_congr rfl fun p _ => congrArg (B p) ?_
  by_cases h0 : ∀ j, p j ≠ 0 <;> by_cases h2 : ∀ j, p j ≠ 2
  · rw [if_pos h0, if_pos h2]
    have e : ∀ i : Fin 2, h (i.predAbove ∘ p) = 0 := fun i => hh _ fun hs => by
      obtain ⟨j, hj⟩ := hs (1 - i)
      have := h0 j; have := h2 j
      simp only [Function.comp_apply] at hj
      clear hs; revert hj; generalize p j = s at *; revert s i; decide
    rw [hg p fun hs => by obtain ⟨j, hj⟩ := hs 0; exact h0 j hj, e, e]
    simp
  · rw [if_pos h0, if_neg h2, hg p fun hs => by obtain ⟨j, hj⟩ := hs 0; exact h0 j hj,
      hh (Fin.predAbove 1 ∘ p) fun hs => by
        obtain ⟨j, hj⟩ := hs 0
        have := h0 j
        simp only [Function.comp_apply] at hj
        revert hj; generalize p j = s at *; revert s; decide]
    simp
  · rw [if_neg h0, if_pos h2, hg p fun hs => by obtain ⟨j, hj⟩ := hs 2; exact h2 j hj,
      hh (Fin.predAbove 0 ∘ p) fun hs => by
        obtain ⟨j, hj⟩ := hs 1
        have := h2 j
        simp only [Function.comp_apply] at hj
        revert hj; generalize p j = s at *; revert s; decide]
    simp
  · rw [if_neg h0, if_neg h2]
    by_cases hs : Function.Surjective p
    · rw [heq p hs]; abel
    · obtain ⟨c, hc⟩ := not_forall.1 hs
      obtain rfl : c = 1 := by
        fin_cases c
        · exact absurd (fun j e => hc ⟨j, e⟩) h0
        · rfl
        · exact absurd (fun j e => hc ⟨j, e⟩) h2
      rw [hg p hs, show Fin.predAbove 0 ∘ p = Fin.predAbove 1 ∘ p from funext fun j => by
        have := fun e => hc ⟨j, e⟩
        simp only [Function.comp_apply]
        generalize p j = s at *; revert s; decide]
      simp

theorem exists_coboundary_blocks (hM : 3 * S.degree ≤ M)
    (φ : V 3) (hε : ∀ i : Fin 3, S.delete i φ = 0)
    (hd : S.extend (Fin.succEmb 3) φ + S.double 1 φ + S.extend Fin.castSuccEmb φ =
      S.double 2 φ + S.double 0 φ)
    (hc : φ + S.permute (finRotate 3) φ +
      S.permute (finRotate 3) (S.permute (finRotate 3) φ) = 0) (m : ℕ) :
    ∃ ψ : V 2, (∀ i : Fin 2, S.delete i ψ = 0) ∧
      S.extend (Fin.succEmb 2) ψ + S.double 1 ψ - S.double 0 ψ
          - S.extend Fin.castSuccEmb ψ =
        ∑ p : Fin m → Fin 3, S.subst (blocks p) (S.linearPart M (S.pull p φ)) := by
  have hmerge : ∀ q : Fin m → Fin 4, Function.Surjective q →
      S.linearPart M (S.pull (Fin.predAbove 0 ∘ q) φ) -
        S.linearPart M (S.pull (Fin.predAbove 1 ∘ q) φ) +
        S.linearPart M (S.pull (Fin.predAbove 2 ∘ q) φ) = 0 := fun q hq => by
    have hb : ∀ (ι : Fin 3 ↪ Fin 4) (c : Fin 4), (∀ s, ι s ≠ c) →
        S.linearPart M (S.pull q (S.extend ι φ)) = 0 := fun ι c hc => by
      obtain ⟨i, rfl⟩ := hq c
      exact S.linearPart_pull_extend ι hc φ
    have e := congrArg (fun x => S.linearPart M (S.pull q x)) hd
    simp only [map_add, hb (Fin.succEmb 3) 0 (by decide), hb Fin.castSuccEmb 3 (by decide),
      double, S.pull_pull, zero_add, add_zero] at e
    rw [e]; abel
  have hcyc : ∀ p : Fin m → Fin 3,
      S.linearPart M (S.pull p φ) + S.linearPart M (S.pull (finRotate 3 ∘ p) φ) +
        S.linearPart M (S.pull (finRotate 3 ∘ finRotate 3 ∘ p) φ) = 0 := fun p => by
    have h1 : (⇑(finRotate 3).symm : Fin 3 → Fin 3) = finRotate 3 ∘ finRotate 3 := by decide
    have h2 : ((finRotate 3).symm : Fin 3 → Fin 3) ∘ (finRotate 3).symm = finRotate 3 := by decide
    rw [permute, S.pull_pull,
      h2, h1] at hc
    have e := congrArg (fun x => S.linearPart M (S.pull p x)) hc
    simp only [S.pull_pull, map_add, map_zero, Function.comp_assoc] at e
    rw [add_right_comm]
    exact e
  obtain ⟨h, h0, hmem, heq⟩ := exists_eq_mergeDifference
    (fun p : Fin m → Fin 3 => S.linearPart M (S.pull p φ)) hmerge fun _ p _ => hcyc p
  have hmem' : ∀ r, ∃ y, S.linearPart M y = h r := fun r => by
    refine (AddSubgroup.closure_le (K := (LinearMap.range (S.linearPart M)).toAddSubgroup)).2 ?_
      (hmem r)
    rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  refine ⟨_, fun i => ?_, S.coboundary_blocks hM _ h (fun p hp =>
    S.linearPart_pull_eq_zero hε hp) h0 hmem' heq rfl⟩
  rw [map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : Function.Surjective r
  · obtain ⟨y, hy⟩ := hmem' r
    rw [← hy, delete, S.pull_blocks_linearPart (a := 1) (by omega) (by omega)]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨j, hj⟩ := hr i
    exact absurd ((congrFun (Finset.mem_filter.1 hp).2 j).trans hj) (Fin.succAbove_ne i (p j))
  · simp [h0 r hr]

omit [CharZero k] in
theorem coboundary_apply (x : V 2) :
    S.coboundary x = S.extend (Fin.succEmb 2) x + S.double 1 x - S.double 0 x -
      S.extend Fin.castSuccEmb x :=
  rfl

/-- An element on three strands that all deletions kill, that is closed and has vanishing cyclic
sum is the coboundary of an element on two strands that both deletions kill. -/
theorem exists_coboundary_of_cyclic (φ : V 3) (hε : ∀ i : Fin 3, S.delete i φ = 0)
    (hd : S.extend (Fin.succEmb 3) φ + S.double 1 φ + S.extend Fin.castSuccEmb φ =
      S.double 2 φ + S.double 0 φ)
    (hc : φ + S.permute (finRotate 3) φ +
      S.permute (finRotate 3) (S.permute (finRotate 3) φ) = 0) :
    ∃ ψ : V 2, (∀ i : Fin 2, S.delete i ψ = 0) ∧ φ = S.coboundary ψ := by
  choose χ hχε hχ using S.exists_coboundary_blocks (M := 3 * S.degree) le_rfl φ hε hd hc
  refine ⟨∑ m ∈ range (3 * S.degree + 1), (m.factorial : k)⁻¹ • χ m,
    fun i => by simp [map_sum, hχε], ?_⟩
  rw [map_sum]
  conv_lhs => rw [← S.sum_blocks_linearPart (M := 3 * S.degree) (by omega) φ]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul, S.coboundary_apply, hχ m]

omit [CharZero k] in
theorem permute_double (σ : Equiv.Perm (Fin 3)) (s : Equiv.Perm (Fin 2)) {i j : Fin 2}
    (h : i.predAbove ∘ σ.symm = s.symm ∘ j.predAbove) (x : V 2) :
    S.permute σ (S.double i x) = S.double j (S.permute s x) := by
  rw [double, double, permute, permute, pull_pull, pull_pull, h]

omit [CharZero k] in
/-- Exchanging the outer strands turns the coboundary into minus that of the exchanged element. -/
theorem permute_coboundary (x : V 2) :
    S.permute (Equiv.swap 0 2) (S.coboundary x) =
      -S.coboundary (S.permute (Equiv.swap 0 1) x) := by
  have hd₀ := S.permute_double (Equiv.swap 0 2) (Equiv.swap 0 1) (i := 0) (j := 1) (by decide) x
  have hd₁ := S.permute_double (Equiv.swap 0 2) (Equiv.swap 0 1) (i := 1) (j := 0) (by decide) x
  simp only [coboundary_apply, map_add, map_sub, hd₀, hd₁, permute_extend, extend_permute,
    show (Fin.succEmb 2).trans (Equiv.swap (0 : Fin 3) 2).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans Fin.castSuccEmb from
        Function.Embedding.ext (by decide),
    show (Fin.castSuccEmb : Fin 2 ↪ Fin 3).trans (Equiv.swap (0 : Fin 3) 2).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succEmb 2) from
        Function.Embedding.ext (by decide)]
  abel

/-- The symmetric part of an element on two strands that both deletions kill. -/
theorem exists_symmetric (ψ : V 2) (hε : ∀ i : Fin 2, S.delete i ψ = 0) :
    ∃ ψ' : V 2, S.permute (Equiv.swap 0 1) ψ' = ψ' ∧ (∀ i : Fin 2, S.delete i ψ' = 0) ∧
      2 • ψ' = ψ + S.permute (Equiv.swap 0 1) ψ := by
  refine ⟨(2 : k)⁻¹ • (ψ + S.permute (Equiv.swap 0 1) ψ), ?_, fun i => ?_, ?_⟩
  · rw [map_smul, map_add, permute_permute, show (Equiv.swap (0 : Fin 2) 1).trans
      (Equiv.swap 0 1) = Equiv.refl _ by decide, add_comm]
    exact congrArg (fun z => (2 : k)⁻¹ • (z + _)) (S.pull_id ψ)
  · have e : S.delete i (S.permute (Equiv.swap 0 1) ψ) = 0 := by
      rw [delete, permute, pull_pull,
        show ((Equiv.swap 0 1).symm ∘ i.succAbove : Fin 1 → Fin 2) =
          (Equiv.swap 0 1 i).succAbove by revert i; decide]
      exact hε _
    rw [map_smul, map_add, hε, e, add_zero, smul_zero]
  · rw [← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]

/-- An element on three strands that all deletions kill, that is skew, closed and has vanishing
cyclic sum is the coboundary of a symmetric element on two strands that both deletions kill. -/
theorem exists_coboundary (φ : V 3) (hε : ∀ i : Fin 3, S.delete i φ = 0)
    (hskew : S.permute (Equiv.swap 0 2) φ = -φ)
    (hd : S.extend (Fin.succEmb 3) φ + S.double 1 φ + S.extend Fin.castSuccEmb φ =
      S.double 2 φ + S.double 0 φ)
    (hc : φ + S.permute (finRotate 3) φ +
      S.permute (finRotate 3) (S.permute (finRotate 3) φ) = 0) :
    ∃ ψ : V 2, S.permute (Equiv.swap 0 1) ψ = ψ ∧ (∀ i : Fin 2, S.delete i ψ = 0) ∧
      φ = S.coboundary ψ := by
  obtain ⟨ψ, hψε, rfl⟩ := S.exists_coboundary_of_cyclic φ hε hd hc
  obtain ⟨ψ', hs, hε', h2⟩ := S.exists_symmetric ψ hψε
  refine ⟨ψ', hs, hε', smul_right_injective _ (two_ne_zero (α := k)) ?_⟩
  rw [permute_coboundary, neg_inj] at hskew
  simp only [← map_smul]
  rw [two_smul k ψ', ← two_smul ℕ ψ', h2, map_add, hskew, map_smul, two_smul]

omit [CharZero k] in
/-- Permuting the three strands of the terms of a coboundary. -/
theorem permute_coboundary_apply (σ : Equiv.Perm (Fin 3)) (x : V 2) :
    S.permute σ (S.coboundary x) =
      S.extend ((Fin.succEmb 2).trans σ.toEmbedding) x + S.pull (Fin.predAbove 1 ∘ σ.symm) x -
        S.pull (Fin.predAbove 0 ∘ σ.symm) x - S.extend (Fin.castSuccEmb.trans σ.toEmbedding) x := by
  simp only [coboundary_apply, map_add, map_sub, permute_extend]
  simp only [double, permute, pull_pull]

omit [CharZero k] in
/-- The linearised hexagon expression of a coboundary, for an element that the exchange of the
strands multiplies by `c`. -/
theorem hexagon_coboundary {c : k} {x : V 2} (h : S.permute (Equiv.swap 0 1) x = c • x) :
    S.permute (finRotate 3) (S.coboundary x) + S.coboundary x -
        S.permute (Equiv.swap 0 1) (S.coboundary x) =
      (1 - c) • S.double 1 x + (c - 1) • S.extend (Fin.succAboveEmb 1) x +
        (c - 1) • S.extend Fin.castSuccEmb x := by
  have e : ∀ ι : Fin 2 ↪ Fin 3,
      S.extend ((Equiv.swap 0 1).toEmbedding.trans ι) x = c • S.extend ι x := fun ι => by
    rw [← extend_permute, h, map_smul]
  have f : S.pull (Fin.predAbove 0 ∘ (finRotate 3).symm) x = c • S.double 1 x := by
    rw [double, ← map_smul, ← h, permute, pull_pull]
    exact congrArg (fun g => S.pull g x) (by decide)
  rw [permute_coboundary_apply, permute_coboundary_apply, coboundary_apply]
  simp only [
    show (Fin.succEmb 2).trans (finRotate 3).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succAboveEmb 1) from
        Function.Embedding.ext (by decide),
    show (Fin.castSuccEmb : Fin 2 ↪ Fin 3).trans (finRotate 3).toEmbedding = Fin.succEmb 2 from
        Function.Embedding.ext (by decide),
    show (Fin.succEmb 2).trans (Equiv.swap (0 : Fin 3) 1).toEmbedding = Fin.succAboveEmb 1 from
        Function.Embedding.ext (by decide),
    show (Fin.castSuccEmb : Fin 2 ↪ Fin 3).trans (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans Fin.castSuccEmb from
        Function.Embedding.ext (by decide),
    show (Fin.predAbove 1 ∘ (finRotate 3).symm : Fin 3 → Fin 2) =
      Fin.predAbove 1 ∘ (Equiv.swap (0 : Fin 3) 1).symm by decide,
    show (Fin.predAbove 0 ∘ (Equiv.swap (0 : Fin 3) 1).symm : Fin 3 → Fin 2) =
      Fin.predAbove 0 by decide, e, f]
  rw [double, double]
  module

/-- An element on three strands that all deletions kill, that is closed and solves the linearised
hexagon equation is the coboundary of a symmetric element on two strands that both deletions
kill. -/
theorem exists_coboundary_of_hexagon (φ : V 3) (hε : ∀ i : Fin 3, S.delete i φ = 0)
    (hd : S.extend (Fin.succEmb 3) φ + S.double 1 φ + S.extend Fin.castSuccEmb φ =
      S.double 2 φ + S.double 0 φ)
    (hh : S.permute (finRotate 3) φ + φ = S.permute (Equiv.swap 0 1) φ) :
    ∃ ψ : V 2, S.permute (Equiv.swap 0 1) ψ = ψ ∧ (∀ i : Fin 2, S.delete i ψ = 0) ∧
      φ = S.coboundary ψ := by
  -- the cyclic sum `C` and its transpose `C'` satisfy `C' = 2 C` and `C = 2 C'`
  let ρ := finRotate 3
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let P : Equiv.Perm (Fin 3) → V 3 := fun σ => S.permute σ φ
  have hid : P (Equiv.refl _) = φ := S.pull_id φ
  have hP : ∀ σ, P (ρ.trans σ) + P σ = P (τ.trans σ) := fun σ => by
    simpa only [map_add, permute_permute] using congrArg (S.permute σ) hh
  have e₀ := hP (Equiv.refl _)
  have e₁ := hP ρ
  have e₂ := hP (ρ.trans ρ)
  have e₃ := hP τ
  have e₄ := hP (τ.trans ρ)
  have e₅ := hP (τ.trans (ρ.trans ρ))
  rw [show ρ.trans (ρ.trans ρ) = Equiv.refl _ by decide] at e₂
  rw [show ρ.trans τ = τ.trans (ρ.trans ρ) by decide, show τ.trans τ = Equiv.refl _ by decide] at e₃
  rw [show ρ.trans (τ.trans ρ) = τ by decide, show τ.trans (τ.trans ρ) = ρ by decide] at e₄
  rw [show ρ.trans (τ.trans (ρ.trans ρ)) = τ.trans ρ by decide,
    show τ.trans (τ.trans (ρ.trans ρ)) = ρ.trans ρ by decide] at e₅
  simp only [Equiv.trans_refl] at e₀
  rw [hid] at e₀ e₂ e₃
  have hc : φ + S.permute (finRotate 3) φ +
      S.permute (finRotate 3) (S.permute (finRotate 3) φ) = 0 := by
    rw [permute_permute]
    change φ + P ρ + P (ρ.trans ρ) = 0
    refine (smul_eq_zero.1 (?_ : (3 : k) • (φ + P ρ + P (ρ.trans ρ)) = 0)).resolve_left
      (by norm_num)
    linear_combination (norm := module)
      (2 : k) • e₀ + (2 : k) • e₁ + (2 : k) • e₂ + e₃ + e₄ + e₅
  obtain ⟨ψ, hψε, rfl⟩ := S.exists_coboundary_of_cyclic φ hε hd hc
  obtain ⟨ψ', hs, hε', h2⟩ := S.exists_symmetric ψ hψε
  refine ⟨ψ', hs, hε', ?_⟩
  -- the antisymmetric part `χ` is additive in each strand, so its coboundary vanishes
  have hχ : S.permute (Equiv.swap 0 1) (ψ - ψ') = (-1 : k) • (ψ - ψ') := by
    rw [neg_one_smul, neg_sub, map_sub, hs, sub_eq_sub_iff_add_eq_add, ← two_nsmul, h2, add_comm]
  have key := S.hexagon_coboundary hχ
  have key' := S.hexagon_coboundary (c := 1) (hs.trans (one_smul k ψ').symm)
  have a₁ : S.double 1 (ψ - ψ') =
      S.extend (Fin.succAboveEmb 1) (ψ - ψ') + S.extend Fin.castSuccEmb (ψ - ψ') := by
    refine smul_right_injective _ (two_ne_zero (α := k)) ?_
    simp only [map_sub] at key ⊢
    linear_combination (norm := module) hh - key' - key
  have hswap : ∀ ι : Fin 2 ↪ Fin 3,
      S.extend ((Equiv.swap 0 1).toEmbedding.trans ι) (ψ - ψ') = -S.extend ι (ψ - ψ') := fun ι => by
    rw [← extend_permute, hχ, map_smul, neg_one_smul]
  have a₀ := congrArg (S.permute ((finRotate 3).trans (finRotate 3))) a₁
  rw [map_add, double, permute_extend, permute_extend, permute, pull_pull,
    show (Fin.predAbove 1 ∘ ((finRotate 3).trans (finRotate 3)).symm : Fin 3 → Fin 2) =
      (Equiv.swap (0 : Fin 2) 1).symm ∘ Fin.predAbove 0 by decide, ← pull_pull,
    show (Fin.succAboveEmb 1).trans ((finRotate 3).trans (finRotate 3)).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succEmb 2) from
        Function.Embedding.ext (by decide),
    show (Fin.castSuccEmb : Fin 2 ↪ Fin 3).trans ((finRotate 3).trans (finRotate 3)).toEmbedding =
      (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (Fin.succAboveEmb 1) from
        Function.Embedding.ext (by decide),
    hswap, hswap, ← permute, hχ, map_smul, neg_one_smul, ← double] at a₀
  rw [← sub_eq_zero, ← map_sub, coboundary_apply]
  linear_combination (norm := abel) a₁ + a₀

end Canon.FiniteType.StrandSystem
