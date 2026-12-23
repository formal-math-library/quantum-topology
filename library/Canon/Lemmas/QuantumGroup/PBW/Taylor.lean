/-
Words in the simple roots: expansion in powers of a letter modulo the radical.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse

/-!
# Expansion of words in powers of a letter

This file continues `Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse`.  Fix a letter `i`
with `c_i ≠ 0` and such that no sum `∑ s < n, q ^ ((i · i) s)` with `n ≥ 1` vanishes (both hold
when `q` is not a root of unity).  Call an element `y` of the space of words *`i`-primitive* when
`derR i y` lies in the radical of the form.

## Main results

* `Words.mem_radical_of_sum_snocR_pow`, `Words.mem_radical_of_sum_consL_pow`: if a sum
  `∑ n < N, y_n θ_i ^ n` (or `∑ n < N, θ_i ^ n y_n`) with `i`-primitive coefficients lies in the
  radical, then every coefficient does.  So, modulo the radical, the sums of the spaces
  `P θ_i ^ n` and of the spaces `θ_i ^ n P` are direct, where `P` is the space of `i`-primitive
  elements.
* `Words.exists_sum_snocR_pow`: every element of weight `ν` is a sum `∑ n < N, s_n θ_i ^ n` with
  `i`-primitive coefficients `s_n` of weight `ν - n α_i`.
* `Words.mem_radical_of_sum_consL_pow_derL`, `Words.mem_radical_of_sum_snocR_pow_derL`: the
  mirror statements for `derL i`.
-/

namespace QuantumGroup

namespace Words

open Finsupp

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

section twist

omit [DecidableEq I] in
/-- The twists for `q` and for `q⁻¹` are inverse to each other. -/
theorem twist_twist_inv (i : I) (x : List I →₀ k) : twist q C i (twist q⁻¹ C i x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single w c =>
    rw [twist_single, map_smul, twist_single, smul_smul, ← Units.val_mul, inv_zpow', ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- An element whose twist lies in the radical lies in the radical. -/
theorem mem_radical_of_twist_mem (i : I) {x : List I →₀ k} (hx : twist q C i x ∈ radical q C) :
    x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [← twist_twist_inv q C i y, ← form_twist, hx]

/-- The skew derivation `derR i` commutes with the twist `τ_j` up to the factor
`q ^ (j · i)`. -/
theorem derR_twist (i j : I) (x : List I →₀ k) :
    derR q C i (twist q C j x) = ((q ^ C.pairing j i : kˣ) : k) • twist q C j (derR q C i x) := by
  have h := derL_twist (q := q) (C := C) i j (rev x)
  have h' := congrArg rev h
  rw [map_smul, ← derR_rev, ← twist_rev, rev_rev, ← twist_rev, ← derR_rev, rev_rev] at h'
  exact h'

omit [DecidableEq I] in
/-- The twist `τ_i` of a left multiple by a power of the letter `i`. -/
theorem twist_consL_pow (i : I) (n : ℕ) (x : List I →₀ k) :
    twist q C i ((consL i ^ n) x) =
      ((q ^ (C.pairing i i * (n : ℤ)) : kˣ) : k) • (consL i ^ n) (twist q C i x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, twist_consL, ih, map_smul, smul_smul,
      Module.End.mul_apply, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

end twist

section radical

/-- The radical is stable under right multiplication by a power of a letter. -/
theorem snocR_pow_mem_radical (j : I) (n : ℕ) {x : List I →₀ k} (hx : x ∈ radical q C) :
    (snocR j ^ n) x ∈ radical q C := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact snocR_mem_radical q C j ih

/-- The radical is stable under left multiplication by a power of a letter. -/
theorem consL_pow_mem_radical (j : I) (n : ℕ) {x : List I →₀ k} (hx : x ∈ radical q C) :
    (consL j ^ n) x ∈ radical q C := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact consL_mem_radical q C j ih

end radical

section weight

omit [DecidableEq I] in
/-- Right multiplication by the `n`-th power of the letter `j` raises the weight by `n α_j`. -/
theorem snocR_pow_mem_wt (j : I) (n : ℕ) {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) :
    (snocR j ^ n) x ∈ wt k (ν + Multiset.replicate n j) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Multiset.replicate_succ, Multiset.add_cons]
    exact snocR_mem_wt ih j

end weight

section derR

variable {q C}

/-- The skew derivation `derR i` on a right multiple `y θ_i ^ (n + 1)` of an `i`-primitive
element `y`: modulo the radical it is `(∑ s ≤ n, q ^ ((i · i) s)) y θ_i ^ n`. -/
theorem derR_snocR_pow_sub_mem_radical (i : I) {y : List I →₀ k}
    (hy : derR q C i y ∈ radical q C) (n : ℕ) :
    derR q C i ((snocR i ^ (n + 1)) y) -
        (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
          (snocR i ^ n) y ∈ radical q C := by
  induction n with
  | zero =>
    rw [pow_one, pow_zero, derR_snocR, if_pos rfl, Finset.sum_range_one, Module.End.one_apply,
      Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_smul, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (snocR_mem_radical q C i hy)
  | succ n ih =>
    have e : derR q C i ((snocR i ^ (n + 1 + 1)) y) -
        (∑ s ∈ Finset.range (n + 1 + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
          (snocR i ^ (n + 1)) y =
        ((q ^ C.pairing i i : kˣ) : k) • snocR i (derR q C i ((snocR i ^ (n + 1)) y) -
          (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
            (snocR i ^ n) y) := by
      have hs : (∑ s ∈ Finset.range (n + 1 + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) =
          ((q ^ C.pairing i i : kˣ) : k) *
            (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) + 1 := by
        rw [Finset.sum_range_succ' _ (n + 1), Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Units.val_mul, ← zpow_add]
          congr 2
          push_cast
          ring
        · simp
      have hp : ∀ m : ℕ, (snocR i ^ (m + 1)) y = snocR i ((snocR i ^ m) y) := fun m => by
        rw [pow_succ', Module.End.mul_apply]
      rw [hp (n + 1), derR_snocR, if_pos rfl, hs, map_sub, map_smul, smul_sub, add_smul, one_smul,
        smul_smul, ← hp n]
      abel
    rw [e]
    exact Submodule.smul_mem _ _ (snocR_mem_radical q C i ih)

/-- The skew derivation `derR i` on a left multiple `θ_i ^ (n + 1) y` of an `i`-primitive
element `y`: modulo the radical it is `(∑ s ≤ n, q ^ ((i · i) s)) θ_i ^ n τ_i y`. -/
theorem derR_consL_pow_sub_mem_radical (i : I) {y : List I →₀ k}
    (hy : derR q C i y ∈ radical q C) (n : ℕ) :
    derR q C i ((consL i ^ (n + 1)) y) -
        (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
          (consL i ^ n) (twist q C i y) ∈ radical q C := by
  induction n with
  | zero =>
    rw [pow_one, pow_zero, derR_consL, if_pos rfl, Finset.sum_range_one, Module.End.one_apply,
      Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_smul, add_sub_cancel_left]
    exact consL_mem_radical q C i hy
  | succ n ih =>
    have e : derR q C i ((consL i ^ (n + 1 + 1)) y) -
        (∑ s ∈ Finset.range (n + 1 + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
          (consL i ^ (n + 1)) (twist q C i y) =
        consL i (derR q C i ((consL i ^ (n + 1)) y) -
          (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
            (consL i ^ n) (twist q C i y)) := by
      have hp : ∀ (m : ℕ) (z : List I →₀ k), (consL i ^ (m + 1)) z = consL i ((consL i ^ m) z) :=
        fun m z => by rw [pow_succ', Module.End.mul_apply]
      rw [hp (n + 1) y, derR_consL, if_pos rfl, twist_consL_pow, Finset.sum_range_succ _ (n + 1),
        map_sub, map_smul, add_smul, ← hp n]
      abel
    rw [e]
    exact consL_mem_radical q C i ih

variable (q C)

/-- Modulo the radical, the sum of the spaces `P θ_i ^ n`, where `P` is the space of
`i`-primitive elements, is direct: if `∑ n < N, y_n θ_i ^ n` lies in the radical and every
`derR i y_n` does, then every `y_n` lies in the radical. -/
theorem mem_radical_of_sum_snocR_pow (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0)
    (N : ℕ) (y : ℕ → List I →₀ k) (hy : ∀ n, derR q C i (y n) ∈ radical q C)
    (h : ∑ n ∈ Finset.range N, (snocR i ^ n) (y n) ∈ radical q C) :
    ∀ n, n < N → y n ∈ radical q C := by
  induction N generalizing y with
  | zero => exact fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply] at h
    have h1 : ∑ n ∈ Finset.range N, (snocR i ^ n)
        ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) • y (n + 1)) ∈
          radical q C := by
      have hd := derR_mem_radical q C hc h
      rw [map_add, map_sum] at hd
      have hd' := Submodule.sub_mem _ hd (hy 0)
      rw [add_sub_cancel_right] at hd'
      have hs := Submodule.sub_mem _ hd' (Submodule.sum_mem (radical q C)
        fun n (_ : n ∈ Finset.range N) => derR_snocR_pow_sub_mem_radical i (hy (n + 1)) n)
      rw [← Finset.sum_sub_distrib] at hs
      simpa only [sub_sub_cancel, map_smul] using hs
    have h2 : ∀ n, n < N → y (n + 1) ∈ radical q C := by
      intro n hn
      have h3 := ih (fun n => (∑ s ∈ Finset.range (n + 1),
        ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) • y (n + 1))
        (fun n => by
          rw [map_smul]
          exact Submodule.smul_mem _ _ (hy (n + 1))) h1 n hn
      exact ((radical q C).smul_mem_iff (hq (n + 1) (Nat.succ_ne_zero n))).mp h3
    intro n hn
    cases n with
    | zero =>
      have h4 := Submodule.sub_mem _ h (Submodule.sum_mem (radical q C)
        fun n (hn : n ∈ Finset.range N) =>
          snocR_pow_mem_radical q C i (n + 1) (h2 n (Finset.mem_range.mp hn)))
      rwa [add_sub_cancel_left] at h4
    | succ n => exact h2 n (Nat.lt_of_succ_lt_succ hn)

/-- Modulo the radical, the sum of the spaces `θ_i ^ n P`, where `P` is the space of
`i`-primitive elements, is direct: if `∑ n < N, θ_i ^ n y_n` lies in the radical and every
`derR i y_n` does, then every `y_n` lies in the radical. -/
theorem mem_radical_of_sum_consL_pow (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0)
    (N : ℕ) (y : ℕ → List I →₀ k) (hy : ∀ n, derR q C i (y n) ∈ radical q C)
    (h : ∑ n ∈ Finset.range N, (consL i ^ n) (y n) ∈ radical q C) :
    ∀ n, n < N → y n ∈ radical q C := by
  induction N generalizing y with
  | zero => exact fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply] at h
    have h1 : ∑ n ∈ Finset.range N, (consL i ^ n)
        ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
          twist q C i (y (n + 1))) ∈ radical q C := by
      have hd := derR_mem_radical q C hc h
      rw [map_add, map_sum] at hd
      have hd' := Submodule.sub_mem _ hd (hy 0)
      rw [add_sub_cancel_right] at hd'
      have hs := Submodule.sub_mem _ hd' (Submodule.sum_mem (radical q C)
        fun n (_ : n ∈ Finset.range N) => derR_consL_pow_sub_mem_radical i (hy (n + 1)) n)
      rw [← Finset.sum_sub_distrib] at hs
      simpa only [sub_sub_cancel, map_smul] using hs
    have h2 : ∀ n, n < N → y (n + 1) ∈ radical q C := by
      intro n hn
      have h3 := ih (fun n => (∑ s ∈ Finset.range (n + 1),
        ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) • twist q C i (y (n + 1)))
        (fun n => by
          rw [map_smul, derR_twist]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
            (twist_mem_radical q C i (hy (n + 1))))) h1 n hn
      exact mem_radical_of_twist_mem q C i
        (((radical q C).smul_mem_iff (hq (n + 1) (Nat.succ_ne_zero n))).mp h3)
    intro n hn
    cases n with
    | zero =>
      have h4 := Submodule.sub_mem _ h (Submodule.sum_mem (radical q C)
        fun n (hn : n ∈ Finset.range N) =>
          consL_pow_mem_radical q C i (n + 1) (h2 n (Finset.mem_range.mp hn)))
      rwa [add_sub_cancel_left] at h4
    | succ n => exact h2 n (Nat.lt_of_succ_lt_succ hn)

/-- Every element of weight `ν` is a sum `∑ n < N, s_n θ_i ^ n` whose coefficients `s_n` are
`i`-primitive modulo the radical and homogeneous of weight `ν - n α_i`. -/
theorem exists_sum_snocR_pow (i : I)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0)
    (ν : Multiset I) (x : List I →₀ k) (hx : x ∈ wt k ν) :
    ∃ (N : ℕ) (s : ℕ → List I →₀ k), x = ∑ n ∈ Finset.range N, (snocR i ^ n) (s n) ∧
      ∀ n, derR q C i (s n) ∈ radical q C ∧
        (s n = 0 ∨ ∃ μ : Multiset I, ν = μ + Multiset.replicate n i ∧ s n ∈ wt k μ) := by
  induction hm : ν.count i generalizing ν x with
  | zero =>
    have hi : i ∉ ν := Multiset.count_eq_zero.mp hm
    refine ⟨1, fun n => if n = 0 then x else 0, by simp, fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn
      refine ⟨?_, Or.inr ⟨ν, by simp, by simpa using hx⟩⟩
      simp only [if_true]
      rw [derR_eq_zero_of_notMem q C hx hi]
      exact Submodule.zero_mem _
    · simp [hn]
  | succ m ih =>
    have hi : i ∈ ν := Multiset.count_pos.mp (by omega)
    obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.count_cons_self] at hm
    obtain ⟨N, t, ht, ht'⟩ := ih ν' (derR q C i x) (derR_mem_wt q C hx) (by omega)
    have hg : ∀ n : ℕ,
        (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) ≠ 0 :=
      fun n => hq (n + 1) (Nat.succ_ne_zero n)
    have hy : ∀ n : ℕ, derR q C i
        ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n) ∈
          radical q C := fun n => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (ht' n).1
    refine ⟨N + 1, fun n => Nat.casesOn n
      (x - ∑ n ∈ Finset.range N, (snocR i ^ (n + 1))
        ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n))
      (fun n => (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n),
      ?_, ?_⟩
    · rw [Finset.sum_range_succ']
      simp
    · intro n
      cases n with
      | zero =>
        refine ⟨?_, Or.inr ⟨i ::ₘ ν', by simp, ?_⟩⟩
        · show derR q C i (x - ∑ n ∈ Finset.range N, (snocR i ^ (n + 1))
            ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n)) ∈
              radical q C
          have hs := Submodule.sum_mem (radical q C)
            fun n (_ : n ∈ Finset.range N) => derR_snocR_pow_sub_mem_radical i (hy n) n
          have e : derR q C i (x - ∑ n ∈ Finset.range N, (snocR i ^ (n + 1))
              ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n)) =
              -∑ n ∈ Finset.range N, (derR q C i ((snocR i ^ (n + 1))
                ((∑ s ∈ Finset.range (n + 1),
                  ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n)) -
                (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k)) •
                  (snocR i ^ n) ((∑ s ∈ Finset.range (n + 1),
                    ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n)) := by
            rw [map_sub, ht, map_sum, Finset.sum_sub_distrib, neg_sub]
            congr 1
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [map_smul, smul_smul, mul_inv_cancel₀ (hg n), one_smul]
          rw [e]
          exact Submodule.neg_mem _ hs
        · show x - ∑ n ∈ Finset.range N, (snocR i ^ (n + 1))
            ((∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n) ∈
              wt k (i ::ₘ ν')
          refine Submodule.sub_mem _ hx (Submodule.sum_mem _ fun n _ => ?_)
          rcases (ht' n).2 with h0 | ⟨μ, hμ, hμ'⟩
          · rw [h0, smul_zero, map_zero]
            exact Submodule.zero_mem _
          · have h1 := snocR_pow_mem_wt i (n + 1) (Submodule.smul_mem _
              (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ hμ')
            rwa [Multiset.replicate_succ, Multiset.add_cons, ← hμ] at h1
      | succ n =>
        refine ⟨hy n, ?_⟩
        rcases (ht' n).2 with h0 | ⟨μ, hμ, hμ'⟩
        · left
          show (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k))⁻¹ • t n = 0
          rw [h0, smul_zero]
        · right
          exact ⟨μ, by rw [hμ, Multiset.replicate_succ, Multiset.add_cons],
            Submodule.smul_mem _ _ hμ'⟩

end derR

section derL

omit [DecidableEq I] in
/-- Reversal exchanges left and right multiplication by a power of a letter. -/
theorem rev_consL_pow (j : I) (n : ℕ) (x : List I →₀ k) :
    rev ((consL j ^ n) x) = (snocR j ^ n) (rev x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, rev_consL, ih, pow_succ', Module.End.mul_apply]

omit [DecidableEq I] in
/-- Reversal exchanges right and left multiplication by a power of a letter. -/
theorem rev_snocR_pow (j : I) (n : ℕ) (x : List I →₀ k) :
    rev ((snocR j ^ n) x) = (consL j ^ n) (rev x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, rev_snocR, ih, pow_succ', Module.End.mul_apply]

/-- The mirror of `mem_radical_of_sum_snocR_pow`: if `∑ n < N, θ_i ^ n y_n` lies in the radical
and every `derL i y_n` does, then every `y_n` lies in the radical. -/
theorem mem_radical_of_sum_consL_pow_derL (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0)
    (N : ℕ) (y : ℕ → List I →₀ k) (hy : ∀ n, derL q C i (y n) ∈ radical q C)
    (h : ∑ n ∈ Finset.range N, (consL i ^ n) (y n) ∈ radical q C) :
    ∀ n, n < N → y n ∈ radical q C := by
  intro n hn
  have h1 := rev_mem_radical q C h
  rw [map_sum] at h1
  simp only [rev_consL_pow] at h1
  have h2 := mem_radical_of_sum_snocR_pow q C i hc hq N (fun n => rev (y n))
    (fun n => by
      rw [derR_rev]
      exact rev_mem_radical q C (hy n)) h1 n hn
  have h3 := rev_mem_radical q C h2
  rwa [rev_rev] at h3

/-- The mirror of `mem_radical_of_sum_consL_pow`: if `∑ n < N, y_n θ_i ^ n` lies in the radical
and every `derL i y_n` does, then every `y_n` lies in the radical. -/
theorem mem_radical_of_sum_snocR_pow_derL (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * (s : ℤ)) : kˣ) : k) ≠ 0)
    (N : ℕ) (y : ℕ → List I →₀ k) (hy : ∀ n, derL q C i (y n) ∈ radical q C)
    (h : ∑ n ∈ Finset.range N, (snocR i ^ n) (y n) ∈ radical q C) :
    ∀ n, n < N → y n ∈ radical q C := by
  intro n hn
  have h1 := rev_mem_radical q C h
  rw [map_sum] at h1
  simp only [rev_snocR_pow] at h1
  have h2 := mem_radical_of_sum_consL_pow q C i hc hq N (fun n => rev (y n))
    (fun n => by
      rw [derR_rev]
      exact rev_mem_radical q C (hy n)) h1 n hn
  have h3 := rev_mem_radical q C h2
  rwa [rev_rev] at h3

end derL

end Words

end QuantumGroup
