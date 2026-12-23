/-
Reversal of words and the radical of the symmetric form on words.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Words

/-!
# Reversal of words and the radical of the form

This file continues `Canon.Lemmas.QuantumGroup.Reducibility.Words`: the space `List I →₀ k` of
words in the simple roots of a Cartan datum, with left and right multiplication by letters, the
twists, the two skew derivations `derL i`, `derR i` and the symmetric form, over any field `k` and
for any unit `q`.

## Main results

* `Words.derR_snocR`, `Words.derL_snocR`: the skew derivations on right multiples of a letter.
* `Words.rev`: reversal of words.  It exchanges left and right multiplication and the two skew
  derivations (`Words.derR_rev`, `Words.derL_rev`), and preserves the form (`Words.form_rev`) and
  its radical.
* `Words.consL_mem_radical`, `Words.snocR_mem_radical`, `Words.twist_mem_radical`: the radical
  is stable under multiplication by letters on both sides and under the twists.
* `Words.comp ν`: the component of weight `ν`; the radical is stable under it
  (`Words.comp_mem_radical`) and contains no non-zero constant (`Words.radical_inf_wt_zero`).
* `Words.mem_radical_of_derL_eq_zero`: an element without constant term whose left derivatives
  all lie in the radical lies in the radical.
* `Words.mem_radical_of_snocR_mem`, `Words.mem_radical_of_consL_mem`: multiplication by the
  letter `i` is injective modulo the radical, when `c_i ≠ 0` and no sum `∑ s < n, q ^ ((i · i) s)`
  with `n ≥ 1` vanishes.
-/

namespace QuantumGroup

namespace Words

open Finsupp

section snoc

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The pairing of a simple root with a word to which a letter is appended. -/
theorem pair_append_singleton (i j : I) (w : List I) :
    pair C i (w ++ [j]) = pair C i w + C.pairing i j := by
  simp [pair]

/-- The pairing of a simple root with a word does not change when the word is reversed. -/
theorem pair_reverse (i : I) (w : List I) : pair C i w.reverse = pair C i w := by
  rw [pair_eq_pairM, pair_eq_pairM, Multiset.coe_reverse]

/-- The twist of a right multiple: `τ_i (x θ_j) = q ^ (i · j) (τ_i x) θ_j`. -/
theorem twist_snocR (i j : I) (x : List I →₀ k) :
    twist q C i (snocR j x) = ((q ^ C.pairing i j : kˣ) : k) • snocR j (twist q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    rw [snocR_single, twist_single, twist_single, map_smul, snocR_single, smul_smul,
      pair_append_singleton, zpow_add, Units.val_mul, mul_comm]

variable [DecidableEq I]

/-- The rule for `derR i` on a right multiple:
`derR i (x θ_j) = δ_ij x + q ^ (i · j) (derR i x) θ_j`. -/
theorem derR_snocR (i j : I) (x : List I →₀ k) :
    derR q C i (snocR j x) =
      (if j = i then x else 0) + ((q ^ C.pairing i j : kˣ) : k) • snocR j (derR q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
    split_ifs <;> abel
  | single w c =>
    induction w generalizing c with
    | nil =>
      have h : snocR j (single ([] : List I) c) = consL j (single [] c) := by simp
      rw [h, derR_consL]
      simp [derRWord]
    | cons l w ih =>
      rw [← consL_single, ← consL_snocR, derR_consL, ih, derR_consL, twist_snocR]
      simp only [map_add, map_smul, smul_add, apply_ite (consL l), apply_ite (snocR j), map_zero,
        smul_ite, smul_zero, consL_snocR]
      abel

/-- The rule for `derL i` on a right multiple:
`derL i (x θ_j) = δ_ij τ_i x + (derL i x) θ_j`. -/
theorem derL_snocR (i j : I) (x : List I →₀ k) :
    derL q C i (snocR j x) = (if j = i then twist q C i x else 0) + snocR j (derL q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
    split_ifs <;> abel
  | single w c =>
    induction w generalizing c with
    | nil =>
      have h : snocR j (single ([] : List I) c) = consL j (single [] c) := by simp
      rw [h, derL_consL]
      simp [derLWord]
    | cons l w ih =>
      rw [← consL_single, ← consL_snocR, derL_consL, ih, derL_consL, twist_consL]
      simp only [map_add, map_smul, smul_add, apply_ite (consL l), apply_ite (snocR j), map_zero,
        smul_ite, smul_zero, consL_snocR]
      abel

end snoc

section reverse

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- Reversal of words, extended linearly: the anti-automorphism of the free algebra on the
letters that fixes every letter. -/
noncomputable def rev : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  lmapDomain k k List.reverse

/-- Reversal on a word. -/
@[simp]
theorem rev_single (w : List I) (c : k) : rev (single w c) = single w.reverse c := by
  simp [rev]

/-- Reversal is an involution. -/
@[simp]
theorem rev_rev (x : List I →₀ k) : rev (rev x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp

/-- Reversal exchanges left and right multiplication by a letter. -/
theorem rev_consL (j : I) (x : List I →₀ k) : rev (consL j x) = snocR j (rev x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp

/-- Reversal exchanges right and left multiplication by a letter. -/
theorem rev_snocR (j : I) (x : List I →₀ k) : rev (snocR j x) = consL j (rev x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp

/-- Reversal does not change the coefficient of the empty word. -/
@[simp]
theorem rev_apply_nil (x : List I →₀ k) : rev x [] = x [] := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    rw [rev_single]
    by_cases hw : w = []
    · subst hw
      simp
    · rw [single_apply, single_apply, if_neg hw,
        if_neg (fun h => hw (List.reverse_eq_nil_iff.mp h))]

/-- Reversal commutes with the twists. -/
theorem twist_rev (i : I) (x : List I →₀ k) : twist q C i (rev x) = rev (twist q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp [pair_reverse]

variable [DecidableEq I]

/-- Reversal exchanges the two skew derivations: `derR i (rev x) = rev (derL i x)`. -/
theorem derR_rev (i : I) (x : List I →₀ k) : derR q C i (rev x) = rev (derL q C i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil => simp [derLWord, derRWord]
    | cons l w ih =>
      rw [← consL_single, rev_consL, derR_snocR, ih, derL_consL, map_add, map_smul, rev_consL,
        apply_ite rev, map_zero]

/-- Reversal exchanges the two skew derivations: `derL i (rev x) = rev (derR i x)`. -/
theorem derL_rev (i : I) (x : List I →₀ k) : derL q C i (rev x) = rev (derR q C i x) := by
  have h := derR_rev q C i (rev x)
  rw [rev_rev] at h
  rw [h, rev_rev]

/-- The form is invariant under reversal of words. -/
theorem form_rev (x y : List I →₀ k) : form q C (rev x) (rev y) = form q C x y := by
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx']
  | single w c =>
    induction w generalizing y c with
    | nil => rw [rev_single, List.reverse_nil, form_nil, form_nil, rev_apply_nil]
    | cons l w ih =>
      rw [← consL_single, rev_consL, form_snocR, derR_rev, ih, form_consL]

/-- Reversal preserves the radical of the form. -/
theorem rev_mem_radical {x : List I →₀ k} (hx : x ∈ radical q C) : rev x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [← rev_rev y, form_rev, hx]

end reverse

section ideal

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The radical is stable under left multiplication by a letter. -/
theorem consL_mem_radical (j : I) {x : List I →₀ k} (hx : x ∈ radical q C) :
    consL j x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [form_consL, hx, mul_zero]

/-- The radical is stable under right multiplication by a letter. -/
theorem snocR_mem_radical (j : I) {x : List I →₀ k} (hx : x ∈ radical q C) :
    snocR j x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [form_snocR, hx, mul_zero]

/-- The twists are self-adjoint for the form. -/
theorem form_twist (i : I) (x y : List I →₀ k) :
    form q C (twist q C i x) y = form q C x (twist q C i y) := by
  induction x using Finsupp.induction_linear generalizing y with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx']
  | single w c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | single w' c' =>
      rw [twist_single, twist_single, map_smul, map_smul, LinearMap.smul_apply]
      by_cases h : (w : Multiset I) = (w' : Multiset I)
      · rw [pair_eq_pairM, pair_eq_pairM, h]
      · rw [form_eq_zero_of_wt_ne q C (single_mem_wt w c) (single_mem_wt w' c') h, smul_zero,
          smul_zero]

/-- The radical is stable under the twists. -/
theorem twist_mem_radical (i : I) {x : List I →₀ k} (hx : x ∈ radical q C) :
    twist q C i x ∈ radical q C := by
  rw [mem_radical] at hx ⊢
  intro y
  rw [form_twist, hx]

end ideal

section components

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

open Classical in
/-- The component of weight `ν` of an element: the part supported on the words whose letters
form the multiset `ν`. -/
noncomputable def comp (ν : Multiset I) : (List I →₀ k) →ₗ[k] (List I →₀ k) where
  toFun := fun x => x.filter fun w => (w : Multiset I) = ν
  map_add' := fun _ _ => Finsupp.filter_add
  map_smul' := fun _ _ => Finsupp.filter_smul

/-- The component of weight `ν` of a word is the word itself if its weight is `ν`, and zero
otherwise. -/
theorem comp_single (ν : Multiset I) (w : List I) (c : k) [Decidable ((w : Multiset I) = ν)] :
    comp ν (single w c) = if (w : Multiset I) = ν then single w c else 0 := by
  classical
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

/-- The component of weight `ν` has weight `ν`. -/
theorem comp_mem_wt (ν : Multiset I) (x : List I →₀ k) : comp ν x ∈ wt k ν := by
  classical
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | single w c =>
    rw [comp_single]
    split_ifs with h
    · rw [← h]
      exact single_mem_wt w c
    · exact Submodule.zero_mem _

/-- An element of weight `ν` is its own component of weight `ν`. -/
theorem comp_of_mem_wt {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) : comp ν x = x := by
  classical
  have h : wt k ν ≤ LinearMap.ker (comp ν - LinearMap.id : (List I →₀ k) →ₗ[k] (List I →₀ k)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : (w : Multiset I) = ν := hw
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, comp_single, if_pos hw',
      LinearMap.id_apply, sub_self]
  have h' := h hx
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h'

/-- An element of a weight `μ ≠ ν` has no component of weight `ν`. -/
theorem comp_of_mem_wt_ne {ν μ : Multiset I} (h : μ ≠ ν) {x : List I →₀ k} (hx : x ∈ wt k μ) :
    comp ν x = 0 := by
  classical
  have h' : wt k μ ≤ LinearMap.ker (comp ν : (List I →₀ k) →ₗ[k] (List I →₀ k)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : (w : Multiset I) ≠ ν := fun hw' => h (by rw [← hw']; exact hw.symm)
    rw [SetLike.mem_coe, LinearMap.mem_ker, comp_single, if_neg hw']
  exact h' hx

variable [DecidableEq I]

/-- Against an element of weight `ν`, only the component of weight `ν` contributes to the
form. -/
theorem form_comp (ν : Multiset I) (x : List I →₀ k) {y : List I →₀ k} (hy : y ∈ wt k ν) :
    form q C (comp ν x) y = form q C x y := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [map_add, hx, hx']
  | single w c =>
    rw [comp_single]
    split_ifs with h
    · rfl
    · rw [map_zero, LinearMap.zero_apply, form_eq_zero_of_wt_ne q C (single_mem_wt w c) hy h]

/-- The radical is stable under taking weight components. -/
theorem comp_mem_radical (ν : Multiset I) {x : List I →₀ k} (hx : x ∈ radical q C) :
    comp ν x ∈ radical q C := by
  refine mem_radical_of_forall_wt q C (comp_mem_wt ν x) fun y hy => ?_
  rw [form_comp q C ν x hy, (mem_radical q C).mp hx]

/-- The radical meets the weight space of the empty word trivially. -/
theorem radical_inf_wt_zero : radical q C ⊓ wt k (0 : Multiset I) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, hx0⟩
  have h : wt k (0 : Multiset I) ≤ LinearMap.ker
      (LinearMap.id - (lsingle ([] : List I)).comp (lapply ([] : List I)) :
        (List I →₀ k) →ₗ[k] (List I →₀ k)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w = [] := by simpa using hw
    subst hw'
    simp
  have h1 := h hx0
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    LinearMap.comp_apply, lapply_apply, lsingle_apply] at h1
  have h2 := (mem_radical q C).mp hx (single [] 1)
  rw [form_apply_nil, one_mul] at h2
  rw [Submodule.mem_bot, h1, h2, single_zero]

/-- An element without constant term all of whose left derivatives lie in the radical lies in
the radical. -/
theorem mem_radical_of_derL_eq_zero {x : List I →₀ k} (h0 : x [] = 0)
    (h : ∀ i, derL q C i x ∈ radical q C) : x ∈ radical q C := by
  rw [mem_radical]
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [map_add, hy, hy']
  | single w c =>
    cases w with
    | nil => rw [form_apply_nil, h0, mul_zero]
    | cons l w =>
      rw [← consL_single, form_apply_consL, (mem_radical q C).mp (h l), mul_zero]

end components

section injective

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- Applying `derR i` more often than the letter `i` occurs in `ν` kills the elements of
weight `ν`. -/
theorem derR_pow_eq_zero_of_mem_wt (i : I) (n : ℕ) :
    ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → ν.count i < n →
      (derR q C i ^ n) x = 0 := by
  induction n with
  | zero => exact fun ν x _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro ν x hx h
    rw [pow_succ, Module.End.mul_apply]
    by_cases hi : i ∈ ν
    · obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hi
      rw [Multiset.count_cons_self] at h
      exact ih ν' _ (derR_mem_wt q C hx) (by omega)
    · rw [derR_eq_zero_of_notMem q C hx hi, map_zero]

/-- The skew derivation `derR i` is locally nilpotent. -/
theorem exists_derR_pow_eq_zero (i : I) (x : List I →₀ k) :
    ∃ n : ℕ, ∀ m, n ≤ m → (derR q C i ^ m) x = 0 := by
  have hx : x ∈ ⨆ ν : Multiset I, wt k ν := by
    rw [iSup_wt]
    trivial
  refine Submodule.iSup_induction (p := wt k)
    (motive := fun x => ∃ n : ℕ, ∀ m, n ≤ m → (derR q C i ^ m) x = 0) hx ?_ ?_ ?_
  · intro ν x hx
    exact ⟨ν.count i + 1, fun m hm => derR_pow_eq_zero_of_mem_wt q C i m ν x hx (by omega)⟩
  · exact ⟨0, fun m _ => map_zero _⟩
  · rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
    exact ⟨max na nb, fun m hm => by
      rw [map_add, ha m (le_trans (le_max_left _ _) hm), hb m (le_trans (le_max_right _ _) hm),
        add_zero]⟩

/-- The radical is stable under the powers of `derR i`, if `c_i ≠ 0`. -/
theorem derR_pow_mem_radical {i : I} (hc : cst q C i ≠ 0) (n : ℕ) {x : List I →₀ k}
    (hx : x ∈ radical q C) : (derR q C i ^ n) x ∈ radical q C := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact derR_mem_radical q C hc ih

/-- The powers of `derR i` on a right multiple of the letter `i`:
`derR i ^ (n + 1) (x θ_i) = q ^ ((i · i) (n + 1)) (derR i ^ (n + 1) x) θ_i +
(∑ s ≤ n, q ^ ((i · i) s)) derR i ^ n x`. -/
theorem derR_pow_succ_snocR (i : I) (x : List I →₀ k) (n : ℕ) :
    (derR q C i ^ (n + 1)) (snocR i x) =
      ((q ^ (C.pairing i i * ((n + 1 : ℕ) : ℤ)) : kˣ) : k) •
          snocR i ((derR q C i ^ (n + 1)) x) +
        (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * s) : kˣ) : k)) •
          (derR q C i ^ n) x := by
  have h1 : ∀ (m : ℕ) (y : List I →₀ k),
      derR q C i ((derR q C i ^ m) y) = (derR q C i ^ (m + 1)) y := fun m y => by
    rw [pow_succ', Module.End.mul_apply]
  induction n with
  | zero =>
    rw [pow_one, pow_zero, derR_snocR, if_pos rfl, Finset.sum_range_one, Module.End.one_apply,
      Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_smul, Nat.cast_one, mul_one, add_comm]
  | succ n ih =>
    have e : ((q ^ (C.pairing i i * ((n + 1 : ℕ) : ℤ)) : kˣ) : k) * ((q ^ C.pairing i i : kˣ) : k) =
        ((q ^ (C.pairing i i * ((n + 1 + 1 : ℕ) : ℤ)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [← h1 (n + 1) (snocR i x), ih, map_add, map_smul, map_smul, derR_snocR, if_pos rfl, h1,
      h1, Finset.sum_range_succ _ (n + 1), smul_add, smul_smul, e, add_smul]
    abel

/-- Right multiplication by the letter `i` is injective modulo the radical, when `c_i ≠ 0` and
the sums `∑ s < n, q ^ ((i · i) s)`, `n ≥ 1`, do not vanish. -/
theorem mem_radical_of_snocR_mem (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * s) : kˣ) : k) ≠ 0)
    {x : List I →₀ k} (hx : snocR i x ∈ radical q C) : x ∈ radical q C := by
  have hstep : ∀ n : ℕ, (derR q C i ^ (n + 1)) x ∈ radical q C →
      (derR q C i ^ n) x ∈ radical q C := by
    intro n hn
    have h1 : (derR q C i ^ (n + 1)) (snocR i x) ∈ radical q C :=
      derR_pow_mem_radical q C hc (n + 1) hx
    have h3 : (∑ s ∈ Finset.range (n + 1), ((q ^ (C.pairing i i * s) : kˣ) : k)) •
        (derR q C i ^ n) x ∈ radical q C := by
      rw [eq_sub_of_add_eq' (derR_pow_succ_snocR q C i x n).symm]
      exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ (snocR_mem_radical q C i hn))
    exact ((radical q C).smul_mem_iff (hq (n + 1) (Nat.succ_ne_zero n))).mp h3
  have hall : ∀ n : ℕ, (derR q C i ^ n) x ∈ radical q C → x ∈ radical q C := by
    intro n
    induction n with
    | zero => exact fun h => by simpa using h
    | succ n ih => exact fun h => ih (hstep n h)
  obtain ⟨N, hN⟩ := exists_derR_pow_eq_zero q C i x
  exact hall N (by
    rw [hN N le_rfl]
    exact Submodule.zero_mem _)

/-- Left multiplication by the letter `i` is injective modulo the radical, when `c_i ≠ 0` and
the sums `∑ s < n, q ^ ((i · i) s)`, `n ≥ 1`, do not vanish. -/
theorem mem_radical_of_consL_mem (i : I) (hc : cst q C i ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → ∑ s ∈ Finset.range n, ((q ^ (C.pairing i i * s) : kˣ) : k) ≠ 0)
    {x : List I →₀ k} (hx : consL i x ∈ radical q C) : x ∈ radical q C := by
  have h := rev_mem_radical q C hx
  rw [rev_consL] at h
  have h' := rev_mem_radical q C (mem_radical_of_snocR_mem q C i hc hq h)
  rwa [rev_rev] at h'

end injective

end Words

end QuantumGroup
