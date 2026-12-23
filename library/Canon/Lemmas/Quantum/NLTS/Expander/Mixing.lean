import Canon.Lemmas.Quantum.NLTS.Expander.ThreeByThree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Mixing families in arbitrarily large finite groups

Averaging over boundedly many elements of `SL(3, ZMod p)`, independently of `p`, contracts
mean-zero functions by an arbitrarily small factor. Hence left multiplication by such a family
carries at most the expected number of edges, up to a small error, between two sets.
-/

namespace NLTS.Expander

open Finset

variable {G : Type*} [Group G] [Fintype G] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Left averaging over a family contracts mean-zero functions by the factor `c`. -/
def Contracts (A : ι → G) (c : ℝ) : Prop :=
  ∀ f : G → ℝ, ∑ x, f x = 0 →
    ∑ x, (∑ a, f (A a * x)) ^ 2 ≤ c ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ∑ x, f x ^ 2

lemma sum_sum_mul_eq_zero (A : ι → G) {f : G → ℝ} (hf : ∑ x, f x = 0) :
    ∑ x, ∑ a, f (A a * x) = 0 := by
  rw [sum_comm]
  exact sum_eq_zero fun a _ ↦ (Equiv.sum_comp (Equiv.mulLeft (A a)) f).trans hf

/-- The products of two contracting families contract by the product of the factors. -/
lemma Contracts.mul {A : ι → G} {B : κ → G} {c d : ℝ} (hA : Contracts A c) (hB : Contracts B d) :
    Contracts (fun q : ι × κ ↦ A q.1 * B q.2) (c * d) := by
  intro f hf
  set h : G → ℝ := fun y ↦ ∑ a, f (A a * y) with hh
  have e : ∀ x, ∑ q : ι × κ, f (A q.1 * B q.2 * x) = ∑ b, h (B b * x) := fun x ↦ by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [hh, mul_assoc]
  calc ∑ x, (∑ q : ι × κ, f (A q.1 * B q.2 * x)) ^ 2
      = ∑ x, (∑ b, h (B b * x)) ^ 2 := by simp only [e]
    _ ≤ d ^ 2 * (Fintype.card κ : ℝ) ^ 2 * ∑ x, h x ^ 2 := hB h (sum_sum_mul_eq_zero A hf)
    _ ≤ d ^ 2 * (Fintype.card κ : ℝ) ^ 2 *
        (c ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ∑ x, f x ^ 2) :=
      mul_le_mul_of_nonneg_left (hA f hf) (by positivity)
    _ = (c * d) ^ 2 * (Fintype.card (ι × κ) : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
      rw [Fintype.card_prod]; push_cast; ring

/-- Every family contracts by the factor one. -/
lemma contracts_one (A : ι → G) : Contracts A 1 := by
  intro f _
  calc ∑ x, (∑ a, f (A a * x)) ^ 2
      ≤ ∑ x, (Fintype.card ι : ℝ) * ∑ a, f (A a * x) ^ 2 :=
        sum_le_sum fun x _ ↦ sq_sum_le_card_mul_sum_sq
    _ = 1 ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ∑ x, f x ^ 2 := by
      rw [← mul_sum, sum_comm]
      have e : ∀ a, ∑ x, f (A a * x) ^ 2 = ∑ x, f x ^ 2 := fun a ↦
        Equiv.sum_comp (Equiv.mulLeft (A a)) fun y ↦ f y ^ 2
      simp only [e, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Relabelling does not change the contraction factor. -/
lemma Contracts.reindex {A : ι → G} {c : ℝ} (hA : Contracts A c) (e : κ ≃ ι) :
    Contracts (A ∘ e) c := by
  intro f hf
  have := hA f hf
  rwa [← Fintype.card_congr e, ← sum_congr rfl fun x _ ↦ congrArg (· ^ 2)
    (e.sum_comp fun a ↦ f (A a * x))] at this

/-- A family of a contracting kind carries few extra edges between any two sets. -/
theorem Contracts.card_edges_le [DecidableEq G] {A : ι → G} {c : ℝ} (hc : 0 ≤ c)
    (hA : Contracts A c) (P Q : Finset G) :
    (((P ×ˢ (univ : Finset ι)).filter fun gi ↦ A gi.2 * gi.1 ∈ Q).card : ℝ) ≤
      Fintype.card ι * ((P.card : ℝ) * Q.card / Fintype.card G +
        c * Real.sqrt ((P.card : ℝ) * Q.card)) := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set q : ℝ := (Q.card : ℝ) / Fintype.card G with hq
  set f : G → ℝ := fun x ↦ (if x ∈ Q then 1 else 0) - q with hfdef
  have hcount : ∑ x : G, (if x ∈ Q then (1 : ℝ) else 0) = Q.card := by simp
  have hf : ∑ x, f x = 0 := by
    simp only [hfdef, sum_sub_distrib, hcount, sum_const, card_univ, nsmul_eq_mul]
    rw [hq, mul_div_cancel₀ _ hG, sub_self]
  have hsq : ∑ x, f x ^ 2 ≤ Q.card := by
    have e : ∀ x, f x ^ 2 = (1 - 2 * q) * (if x ∈ Q then 1 else 0) + q ^ 2 := fun x ↦ by
      simp only [hfdef]; split_ifs <;> ring
    simp only [e, sum_add_distrib, ← mul_sum, hcount, sum_const, card_univ, nsmul_eq_mul]
    have e' : (Fintype.card G : ℝ) * q = Q.card := by rw [hq, mul_div_cancel₀ _ hG]
    have : 0 ≤ q * (Q.card : ℝ) := by positivity
    linear_combination this + q * e'
  have hedges : (((P ×ˢ (univ : Finset ι)).filter fun gi ↦ A gi.2 * gi.1 ∈ Q).card : ℝ) =
      Fintype.card ι * ((P.card : ℝ) * q) + ∑ x ∈ P, ∑ a, f (A a * x) := by
    rw [card_filter, Nat.cast_sum, sum_product]
    simp only [hfdef, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    ring
  have hcs : ∑ x ∈ P, ∑ a, f (A a * x) ≤
      Fintype.card ι * (c * Real.sqrt ((P.card : ℝ) * Q.card)) := by
    have h₁ : (∑ x ∈ P, ∑ a, f (A a * x)) ^ 2 ≤
        (Fintype.card ι * c) ^ 2 * ((P.card : ℝ) * Q.card) := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      calc (P.card : ℝ) * ∑ x ∈ P, (∑ a, f (A a * x)) ^ 2
          ≤ P.card * (c ^ 2 * (Fintype.card ι : ℝ) ^ 2 * Q.card) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine (sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _).trans ((hA f hf).trans ?_)
            gcongr
        _ = _ := by ring
    calc _ ≤ |∑ x ∈ P, ∑ a, f (A a * x)| := le_abs_self _
      _ ≤ Real.sqrt ((Fintype.card ι * c) ^ 2 * ((P.card : ℝ) * Q.card)) :=
        Real.abs_le_sqrt h₁
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  rw [hedges, mul_add, hq, ← mul_div_assoc]
  linarith

/-- Repeating every label `4 * s` times does not change the mixing bound. -/
theorem Contracts.exists_padded [DecidableEq G] {D : ℕ} {A : Fin D → G} {c : ℝ} (hc : 0 ≤ c)
    (hA : Contracts A c) (s : ℕ) : ∃ α : Fin (4 * (D * s)) → G, ∀ P Q : Finset G,
      (((P ×ˢ (univ : Finset (Fin (4 * (D * s))))).filter fun gi ↦ α gi.2 * gi.1 ∈ Q).card : ℝ) ≤
        (4 * (D * s) : ℕ) * ((P.card : ℝ) * Q.card / Fintype.card G +
          c * Real.sqrt ((P.card : ℝ) * Q.card)) := by
  have e : Fin (4 * (D * s)) ≃ Fin D × Fin (4 * s) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  have h := (hA.mul (contracts_one (fun _ : Fin (4 * s) ↦ (1 : G)))).reindex e
  rw [mul_one] at h
  refine ⟨(fun q : Fin D × Fin (4 * s) ↦ A q.1 * 1) ∘ e, fun P Q ↦ ?_⟩
  have := h.card_edges_le hc P Q
  rwa [Fintype.card_fin] at this

/-- The lazy averages over the elementary generators contract uniformly in the prime, and so their
powers contract arbitrarily much. -/
theorem exists_contracting_power {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime],
      ∃ A : Fin D → Matrix.SpecialLinearGroup (Fin 3) (ZMod p), Contracts A ε := by
  obtain ⟨κ₀, hκ, hκ₁, hgap⟩ := exists_elementary_gap
  set k : ℕ := Fintype.card (Option (Fin 3 × Fin 3 × Bool)) with hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Fintype.card_pos
  set ν : ℝ := Real.sqrt (1 - κ₀ / (k : ℝ) ^ 2) with hν
  have hratio : κ₀ / (k : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hν₁ : ν < 1 := by
    rw [hν, Real.sqrt_lt' one_pos]
    have : 0 < κ₀ / (k : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hε hν₁
  refine ⟨k ^ t, pow_pos Fintype.card_pos t, fun p _ ↦ ?_⟩
  let A : Option (Fin 3 × Fin 3 × Bool) → Matrix.SpecialLinearGroup (Fin 3) (ZMod p)
    | none => 1
    | some (i, j, b) => elementary i j (if b then 1 else -1)
  have hA : Contracts A ν := by
    intro f hf
    obtain ⟨i, j, b, hs⟩ := hgap p f hf
    set N := ∑ x, f x ^ 2 with hN
    have trans_sq : ∀ a, ∑ x, f (A a * x) ^ 2 = N := fun a ↦
      Equiv.sum_comp (Equiv.mulLeft (A a)) fun y ↦ f y ^ 2
    have var : ∀ x, ∑ a, ∑ a', (f (A a * x) - f (A a' * x)) ^ 2 =
        2 * k * (∑ a, f (A a * x) ^ 2) - 2 * (∑ a, f (A a * x)) ^ 2 := fun x ↦ by
      have e : ∀ a a', (f (A a * x) - f (A a' * x)) ^ 2 =
          f (A a * x) ^ 2 + f (A a' * x) ^ 2 - 2 * (f (A a * x) * f (A a' * x)) := fun a a' ↦ by
        ring
      simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum, ← sum_mul, ← hk]
      ring
    have two : 2 * (κ₀ * N) ≤ ∑ a, ∑ a', ∑ x, (f (A a * x) - f (A a' * x)) ^ 2 := by
      rw [← sum_product']
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ {(some (i, j, b), none), (none, some (i, j, b))})
        fun q _ _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _)
      rw [sum_pair (by simp)]
      have e : ∑ x, (f (A none * x) - f (A (some (i, j, b)) * x)) ^ 2 =
          ∑ x, (f (A (some (i, j, b)) * x) - f (A none * x)) ^ 2 :=
        sum_congr rfl fun x _ ↦ by ring
      rw [e]
      simp only [A, one_mul]
      linarith
    have total : ∑ a, ∑ a', ∑ x, (f (A a * x) - f (A a' * x)) ^ 2 =
        2 * (k : ℝ) ^ 2 * N - 2 * ∑ x, (∑ a, f (A a * x)) ^ 2 := by
      rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
      simp only [var, sum_sub_distrib, ← mul_sum]
      rw [sum_comm]
      simp only [trans_sq, sum_const, card_univ, nsmul_eq_mul, ← hk]
      ring
    rw [hν, Real.sq_sqrt (by linarith), sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  have powers : ∀ t : ℕ, ∃ B : Fin (k ^ t) → Matrix.SpecialLinearGroup (Fin 3) (ZMod p),
      Contracts B (ν ^ t) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ ↦ 1, by rw [pow_zero]; exact contracts_one _⟩
    | succ t ih =>
      obtain ⟨B, hB⟩ := ih
      rw [pow_succ ν]
      exact ⟨_, (hB.mul hA).reindex (Fintype.equivOfCardEq (α := Fin (k ^ (t + 1)))
        (by simp [hk, pow_succ]))⟩
  obtain ⟨B, hB⟩ := powers t
  refine ⟨B, fun f hf ↦ (hB f hf).trans ?_⟩
  gcongr

/-- **Mixing families.** For every error `ε` there are arbitrarily large label sets, of size
divisible by four, that mix with error `ε` in arbitrarily large finite groups. -/
theorem exists_mixing_families (ε : ℝ) (hε : 0 < ε) (r₀ : ℕ) :
    ∃ r, r₀ ≤ r ∧ ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G),
      N ≤ Fintype.card G ∧ ∃ α : Fin (4 * r) → G, ∀ P Q : Finset G,
        (((P ×ˢ (univ : Finset (Fin (4 * r)))).filter fun gi ↦ α gi.2 * gi.1 ∈ Q).card : ℝ) ≤
          (4 * r : ℕ) * ((P.card : ℝ) * Q.card / Fintype.card G +
            ε * Real.sqrt ((P.card : ℝ) * Q.card)) := by
  obtain ⟨D, hD, hfam⟩ := exists_contracting_power hε
  refine ⟨D * (r₀ + 1), (Nat.le_succ r₀).trans (Nat.le_mul_of_pos_left _ hD), fun N ↦ ?_⟩
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 2)
  have := Fact.mk hp
  refine ⟨Matrix.SpecialLinearGroup (Fin 3) (ZMod p), inferInstance, inferInstance,
    inferInstance, ?_, ?_⟩
  · refine le_trans ?_ (Fintype.card_le_of_injective
      (fun t : ZMod p ↦ elementary (0 : Fin 3) 1 t) fun s t h ↦ ?_)
    · rw [ZMod.card]; omega
    · have e := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) (ZMod p) ↦ M.1 0 1) h
      simpa [elementary_coe, Matrix.transvection] using e
  obtain ⟨A, hA⟩ := hfam p
  exact hA.exists_padded hε.le (r₀ + 1)

end NLTS.Expander
