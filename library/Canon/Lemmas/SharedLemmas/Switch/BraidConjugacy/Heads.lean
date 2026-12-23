import Canon.Lemmas.Garside.GroupNormalForm

/-!
# Heads and complements in a Garside structure

The head of a positive element is its greatest simple prefix. This file shows that heads are
carried to heads by conjugation with powers of `Δ`, and finds the head of the inverse of a
product: if `l ++ [B]` is greedy and has `k` factors, then the complement `B⁻¹ * Δ` of the last
factor is the head of `(l ++ [B]).prod⁻¹ * Δ ^ k`.
-/

namespace SharedLemmas.BraidConjugacy

open Garside

variable {G : Type*} [Group G] {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- Conjugation by a power of `Δ` carries the head of an element to the head of its conjugate. -/
theorem isHead_conj_zpow (h : IsGarside P Δ ℓ) (k : ℤ) {x a : G} (ha : IsHead P Δ x a) :
    IsHead P Δ ((Δ ^ k)⁻¹ * x * Δ ^ k) ((Δ ^ k)⁻¹ * a * Δ ^ k) := by
  refine ⟨h.isSimple_conj_zpow k ha.1, ?_, fun s hs hsx => ?_⟩
  · have e : ((Δ ^ k)⁻¹ * a * Δ ^ k)⁻¹ * ((Δ ^ k)⁻¹ * x * Δ ^ k) =
        (Δ ^ k)⁻¹ * (a⁻¹ * x) * Δ ^ k := by group
    rw [Prefix, e]
    exact h.conj_zpow_mem k ha.2.1
  · have hs' := h.isSimple_conj_zpow (-k) hs
    have e₁ : ((Δ ^ (-k))⁻¹ * s * Δ ^ (-k))⁻¹ * x =
        (Δ ^ (-k))⁻¹ * (s⁻¹ * ((Δ ^ k)⁻¹ * x * Δ ^ k)) * Δ ^ (-k) := by group
    have h₁ := ha.2.2 _ hs' (by rw [Prefix, e₁]; exact h.conj_zpow_mem (-k) hsx)
    have e₂ : s⁻¹ * ((Δ ^ k)⁻¹ * a * Δ ^ k) =
        (Δ ^ k)⁻¹ * (((Δ ^ (-k))⁻¹ * s * Δ ^ (-k))⁻¹ * a) * Δ ^ k := by group
    rw [Prefix, e₂]
    exact h.conj_zpow_mem k h₁

/-- The complement `A⁻¹ * Δ` of a simple element is simple. -/
theorem isSimple_inv_mul_delta (h : IsGarside P Δ ℓ) {A : G} (hA : IsSimple P Δ A) :
    IsSimple P Δ (A⁻¹ * Δ) := by
  refine h.isSimple_of_mul hA.1 hA.2 ?_
  rw [mul_inv_cancel_left]
  exact h.isSimple_delta

/-- If the simple element `A` is the head of its product with the simple element `B`, then the
complement of `B` is the head of its product with the conjugate by `Δ` of the complement of
`A`. -/
theorem isHead_complement (h : IsGarside P Δ ℓ) {A B : G} (hA : IsSimple P Δ A)
    (hB : IsSimple P Δ B) (hAB : IsHead P Δ (A * B) A) :
    IsHead P Δ (B⁻¹ * Δ * (Δ⁻¹ * (A⁻¹ * Δ) * Δ)) (B⁻¹ * Δ) := by
  have hB' := isSimple_inv_mul_delta h hB
  refine ⟨hB', prefix_mul_right _ (h.conj_mem _ hA.2), fun s hs hsx => ?_⟩
  -- the least common multiple `m = B⁻¹ * Δ * t` of `B⁻¹ * Δ` and `s`
  obtain ⟨m, hBm, hsm, hm⟩ := h.exists_lcm _ hB'.1 s hs.1 Δ hB'.2 hs.2
  -- the conjugate `r` of `t` is a common prefix of `B` and of the complement of `A`
  have hr : Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹ ∈ P := h.conj_mem' _ hBm
  have hrB : Prefix P (Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹) B := by
    have := h.conj_mem' _ (hm Δ hB'.2 hs.2)
    have e : (Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹)⁻¹ * B = Δ * (m⁻¹ * Δ) * Δ⁻¹ := by group
    rw [Prefix, e]
    exact this
  have hrA : Prefix P (Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹) (A⁻¹ * Δ) := by
    have := h.conj_mem' _ (hm _ (prefix_mul_right _ (h.conj_mem _ hA.2)) hsx)
    have e : (Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹)⁻¹ * (A⁻¹ * Δ) =
        Δ * (m⁻¹ * (B⁻¹ * Δ * (Δ⁻¹ * (A⁻¹ * Δ) * Δ))) * Δ⁻¹ := by group
    rw [Prefix, e]
    exact this
  -- so `A * r` is a simple prefix of `A * B`, and `r` is trivial
  have hAr : IsSimple P Δ (A * (Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹)) := by
    refine ⟨Submonoid.mul_mem _ hA.1 hr, ?_⟩
    have := (prefix_mul_left_iff A _ _).2 hrA
    rwa [mul_inv_cancel_left] at this
  have h₁ := hAB.2.2 _ hAr ((prefix_mul_left_iff A _ _).2 hrB)
  have h₂ := h.prefix_antisymm h₁ (prefix_mul_right A hr)
  have h₃ : m = B⁻¹ * Δ := by
    have h₄ : Δ * ((B⁻¹ * Δ)⁻¹ * m) * Δ⁻¹ = 1 := mul_eq_left.1 h₂
    have h₅ : (B⁻¹ * Δ)⁻¹ * m = 1 := by
      have := congrArg (fun t => Δ⁻¹ * t * Δ) h₄
      simpa [mul_assoc] using this
    exact (inv_mul_eq_one.1 h₅).symm
  rw [← h₃]
  exact hsm

/-- **The head of an inverse.** If `l ++ [B]` is greedy, then the complement `B⁻¹ * Δ` of its
last factor is the head of `(l ++ [B]).prod⁻¹ * Δ ^ (l.length + 1)`. -/
theorem isHead_inv_prod_mul_pow (h : IsGarside P Δ ℓ) {l : List G} {B : G}
    (hl : IsGreedy P Δ (l ++ [B])) :
    IsHead P Δ ((l ++ [B]).prod⁻¹ * Δ ^ (l.length + 1)) (B⁻¹ * Δ) := by
  induction l using List.reverseRecOn generalizing B with
  | nil =>
    simpa using IsGarside.isHead_self (isSimple_inv_mul_delta h (hl.isSimple B (by simp)))
  | append_singleton l A ih =>
    have hB := hl.isSimple B (by simp)
    have hA := hl.isSimple A (by simp)
    have hl' : IsGreedy P Δ (l ++ [A]) :=
      ⟨fun C hC => hl.1 C (List.mem_append_left _ hC), hl.2.left_of_append⟩
    have hAB : IsHead P Δ (A * B) A := by
      have := hl.2
      rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at this
      exact this.2.1
    have hy := ih hl'
    have hyP : (l ++ [A]).prod⁻¹ * Δ ^ (l.length + 1) ∈ P := by
      have := h.prod_simples_prefix_pow hl'.isSimple
      rwa [List.length_append, List.length_singleton] at this
    have hy' := isHead_conj_zpow h 1 hy
    simp only [zpow_one] at hy'
    have key := h.isHead_mul_head (isSimple_inv_mul_delta h hB).1 (h.conj_mem _ hyP) hy'
      (isHead_complement h hA hB hAB)
    have e : (l ++ [A] ++ [B]).prod⁻¹ * Δ ^ ((l ++ [A]).length + 1) =
        B⁻¹ * Δ * (Δ⁻¹ * ((l ++ [A]).prod⁻¹ * Δ ^ (l.length + 1)) * Δ) := by
      rw [List.prod_append, List.prod_singleton, List.length_append, List.length_singleton,
        pow_succ _ (l.length + 1)]
      group
    rw [e]
    exact key

end SharedLemmas.BraidConjugacy
