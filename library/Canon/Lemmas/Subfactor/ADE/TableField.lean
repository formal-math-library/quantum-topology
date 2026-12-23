import Canon.Lemmas.Subfactor.ADE.CupInsertion
import Mathlib.Data.Complex.Basic

/-!
# Cap-free eigenfunctions given by a table

Closed walks of length `L` on the vertices `0, …, n - 1` are coded by numbers in base `n`, values
in `ℤ[η]` by four integers. A table gives the values at one walk of each orbit of the rotation.
If the entries pass three checks on numbers, closedness, equivariance and every cap, then the
function it gives is killed by the caps and has eigenvalue `η`
(`Subfactor.WalkTable.isCapFree_field`).
-/

open Finset

namespace Subfactor

namespace WalkTable

/-- Coefficients with respect to `1, η, η², η³`. -/
abbrev Coeffs : Type := ℤ × ℤ × ℤ × ℤ

/-- A search tree of codes with values. -/
inductive Tree : Type
  | nil
  | node (l : Tree) (key : ℕ) (val : Coeffs) (r : Tree)

/-- The lookup. -/
def Tree.find : Tree → ℕ → Option Coeffs
  | .nil, _ => none
  | .node l key val r, c =>
    if c = key then some val else if c < key then l.find c else r.find c

/-- The keys. -/
def Tree.keys : Tree → List ℕ
  | .nil => []
  | .node l key _ r => key :: (l.keys ++ r.keys)

/-- A code found in a tree is one of its keys. -/
theorem Tree.mem_keys {c : ℕ} {v : Coeffs} : ∀ {T : Tree}, T.find c = some v → c ∈ T.keys
  | .node l key val r, h => by
    simp only [Tree.find] at h
    simp only [Tree.keys, List.mem_cons, List.mem_append]
    split_ifs at h with h1 h2
    · exact .inl h1
    · exact .inr (.inl (Tree.mem_keys h))
    · exact .inr (.inr (Tree.mem_keys h))

/-- The code of a list of digits. -/
def code (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: w => a + n * code n w

/-- The code of a word with one more digit at the end. -/
theorem code_append_singleton (n a : ℕ) : ∀ w : List ℕ,
    code n (w ++ [a]) = code n w + a * n ^ w.length
  | [] => by simp [code]
  | b :: w => by simp [code, code_append_singleton n a w, pow_succ]; ring

/-- The code of a word of digits less than `n` gives back its digits. -/
theorem code_div_pow_mod (n : ℕ) : ∀ (w : List ℕ) (j : ℕ), (∀ a ∈ w, a < n) → (hj : j < w.length) →
    code n w / n ^ j % n = w[j]
  | a :: w, 0, h, _ => by
    rw [pow_zero, Nat.div_one, code, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h a (List.mem_cons_self ..))]
    rfl
  | a :: w, j + 1, h, hj => by
    have ha := h a (List.mem_cons_self ..)
    rw [code, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt ha), Nat.div_eq_of_lt ha, zero_add,
      code_div_pow_mod n w j (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simpa using hj)]
    rfl

/-- The code of the rotated walk. -/
def rotate (n L c : ℕ) : ℕ := c / n + c % n * n ^ (L - 1)

/-- The code with another first digit. -/
def setFirst (n c b : ℕ) : ℕ := b + n * (c / n)

/-- The value of a code: that of the first of its rotations in the tree, multiplied back. -/
def value (n L : ℕ) (T : Tree) (sh : Coeffs → Coeffs) : ℕ → ℕ → Coeffs
  | 0, _ => 0
  | s + 1, c => match T.find c with
    | some v => sh^[s + 1] v
    | none => value n L T sh s (rotate n L c)

/-- A code of nonzero value has one of its rotations among the keys. -/
theorem exists_of_value_ne_zero {n L : ℕ} {T : Tree} {sh : Coeffs → Coeffs} :
    ∀ s c, value n L T sh s c ≠ 0 → ∃ i < s, (rotate n L)^[i] c ∈ T.keys
  | 0, _, h => absurd rfl h
  | s + 1, c, h => by
    rw [value] at h
    match hf : T.find c with
    | some v => exact ⟨0, Nat.succ_pos _, Tree.mem_keys hf⟩
    | none =>
      rw [hf] at h
      obtain ⟨i, hi, hm⟩ := exists_of_value_ne_zero s _ h
      exact ⟨i + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- The three checks at the rotations of one key. -/
def check (n L : ℕ) (T : Tree) (sh : Coeffs → Coeffs) (adj : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | s + 1, c =>
    adj (c % n) (c / n % n) &&
    (value n L T sh L (rotate n L c) == sh (value n L T sh L c)) &&
    (c / n ^ (L - 1) % n != c / n % n ||
      ((List.range n).map fun b => value n L T sh L (setFirst n c b)).sum == 0) &&
    check n L T sh adj s (rotate n L c)

/-- A passed check holds at each of the rotations checked. -/
theorem check_iterate {n L : ℕ} {T : Tree} {sh : Coeffs → Coeffs} {adj : ℕ → ℕ → Bool} :
    ∀ s c, check n L T sh adj s c = true → ∀ i < s,
      adj ((rotate n L)^[i] c % n) ((rotate n L)^[i] c / n % n) = true ∧
      value n L T sh L (rotate n L ((rotate n L)^[i] c)) =
        sh (value n L T sh L ((rotate n L)^[i] c)) ∧
      ((rotate n L)^[i] c / n ^ (L - 1) % n = (rotate n L)^[i] c / n % n →
        ((List.range n).map fun b =>
          value n L T sh L (setFirst n ((rotate n L)^[i] c) b)).sum = 0)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | s + 1, c, h, 0, _ => by
    simp only [check, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    exact ⟨h1, h2, fun e => h3.resolve_left (not_not_intro e)⟩
  | s + 1, c, h, i + 1, hi => by
    simp only [check, Bool.and_eq_true] at h
    rw [Function.iterate_succ_apply]
    exact check_iterate s _ h.2 i (by omega)

/-- The value of four coefficients. -/
noncomputable def eval (η : ℂ) (c : Coeffs) : ℂ :=
  c.1 + c.2.1 * η + c.2.2.1 * η ^ 2 + c.2.2.2 * η ^ 3

/-- The value of zero coefficients is zero. -/
theorem eval_zero (η : ℂ) : eval η 0 = 0 := by simp [eval]

/-- The value is additive in the coefficients. -/
theorem eval_add (η : ℂ) (a b : Coeffs) : eval η (a + b) = eval η a + eval η b := by
  simp [eval]; ring

/-- The value of a sum is the sum of the values. -/
theorem eval_sum (η : ℂ) : ∀ l : List Coeffs, eval η l.sum = (l.map (eval η)).sum
  | [] => eval_zero η
  | a :: l => by simp [eval_add, eval_sum η l]

variable {n L : ℕ} [NeZero L]

/-- The digits of a walk. -/
def digits (l : ZMod L → Fin n) : List ℕ := List.ofFn fun j : Fin L => (l (j.val : ZMod L)).val

/-- **The function of a table.** -/
noncomputable def field (η : ℂ) (T : Tree) (sh : Coeffs → Coeffs) (l : ZMod L → Fin n) : ℂ :=
  eval η (value n L T sh L (code n (digits l)))

/-- The code of a walk gives back its vertices. -/
theorem digit_eq (l : ZMod L → Fin n) (j : ZMod L) :
    code n (digits l) / n ^ j.val % n = (l j).val := by
  rw [code_div_pow_mod n (digits l) j.val (fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact (l _).isLt) (by simpa [digits] using ZMod.val_lt j)]
  simp [digits]

/-- The first digit of a walk is its vertex at `0`. -/
theorem digits_cons {L : ℕ} [NeZero (L + 1)] (l : ZMod (L + 1) → Fin n) :
    digits l = (l 0).val :: List.ofFn fun j : Fin L => (l (j.val + 1 : ℕ)).val := by
  rw [digits, List.ofFn_succ]
  simp

/-- Rotating a walk rotates its code. -/
theorem code_rotate (l : ZMod L → Fin n) :
    code n (digits fun j => l (j + 1)) = rotate n L (code n (digits l)) := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, (Nat.succ_pred (NeZero.ne L)).symm⟩
  have e : digits (fun j => l (j + 1)) =
      (List.ofFn fun j : Fin M => (l (j.val + 1 : ℕ)).val) ++ [(l 0).val] := by
    rw [digits, List.ofFn_succ_last]
    congr 2
    · funext j; simp
    · have : ((M + 1 : ℕ) : ZMod (M + 1)) = 0 := ZMod.natCast_self _
      push_cast at this
      simp [this]
  rw [e, code_append_singleton, digits_cons, code, rotate, Nat.add_mul_div_left _ _ (l 0).pos,
    Nat.div_eq_of_lt (l 0).isLt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (l 0).isLt, List.length_ofFn, Nat.add_sub_cancel]

/-- Rotating a walk repeatedly rotates its code as often. -/
theorem code_iterate (i : ℕ) (l : ZMod L → Fin n) :
    code n (digits fun j : ZMod L => l (j + i)) = (rotate n L)^[i] (code n (digits l)) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, ← code_rotate]
    congr 2
    funext j
    push_cast
    rw [add_assoc, add_comm (1 : ZMod L)]

/-- Changing the first vertex of a walk changes the first digit of its code. -/
theorem code_update (l : ZMod L → Fin n) (b : Fin n) :
    code n (digits (Function.update l 0 b)) = setFirst n (code n (digits l)) b.val := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, (Nat.succ_pred (NeZero.ne L)).symm⟩
  rw [digits_cons, digits_cons l, code, code, setFirst, Nat.add_mul_div_left _ _ (l 0).pos,
    Nat.div_eq_of_lt (l 0).isLt, zero_add, Function.update_self]
  congr 3
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  rw [Function.update_of_ne]
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
  omega

/-- **The function of a table that passes the checks is cap-free with eigenvalue `η`.** -/
theorem isCapFree_field {η : ℂ} {T : Tree} {sh : Coeffs → Coeffs} {adj : Fin n → Fin n → Prop}
    [DecidableRel adj] {adjB : ℕ → ℕ → Bool} (hadj : ∀ a b : Fin n, adjB a b = true → adj a b)
    (hL : 1 < L) (hη : η ≠ 0) (hsh : ∀ c, eval η (sh c) = η * eval η c)
    (h : ∀ c ∈ T.keys, check n L T sh adjB L c = true) :
    CupInsertion.IsCapFree adj (field (L := L) (n := n) η T sh) η := by
  have : Fact (1 < L) := ⟨hL⟩
  -- a walk with a non-zero value is a rotation of a key
  have hhit : ∀ l : ZMod L → Fin n, field η T sh l ≠ 0 → ∀ t : ℕ,
      ∃ i < L, ∃ c ∈ T.keys, (rotate n L)^[i] c = code n (digits fun j : ZMod L => l (j + t)) := by
    intro l hl t
    obtain ⟨i, -, hm⟩ := exists_of_value_ne_zero L (code n (digits l)) fun h0 =>
      hl (by rw [field, h0, eval_zero])
    refine ⟨((t : ZMod L) - i).val, ZMod.val_lt _, _, hm, ?_⟩
    rw [← code_iterate i l, ← code_iterate]
    congr 2
    funext j
    congr 1
    rw [ZMod.natCast_zmod_val]
    ring
  have hrot : ∀ l : ZMod L → Fin n, field η T sh (fun j => l (j + 1)) = η * field η T sh l := by
    intro l
    by_cases hz : field η T sh l = 0 ∧ field η T sh (fun j => l (j + 1)) = 0
    · rw [hz.1, hz.2, mul_zero]
    obtain ⟨i, hi, c, hc, hcode⟩ : ∃ i < L, ∃ c ∈ T.keys,
        (rotate n L)^[i] c = code n (digits l) := by
      rcases not_and_or.mp hz with h0 | h0
      · simpa using hhit l h0 0
      · have := hhit _ h0 (L - 1)
        rwa [show (fun j : ZMod L => l (j + ((L - 1 : ℕ) : ZMod L) + 1)) = l from
          funext fun j => by rw [Nat.cast_sub hL.le, ZMod.natCast_self]; simp] at this
    obtain ⟨-, h2, -⟩ := check_iterate L c (h c hc) i hi
    rw [hcode] at h2
    rw [field, field, code_rotate, h2, hsh]
  refine ⟨fun l hl j => ?_, fun l t ht => ?_, hrot⟩
  · obtain ⟨i, hi, c, hc, hcode⟩ := hhit l hl j.val
    obtain ⟨h1, -, -⟩ := check_iterate L c (h c hc) i hi
    rw [hcode] at h1
    have e0 := digit_eq (fun x => l (x + (j.val : ZMod L))) 0
    have e1 := digit_eq (fun x => l (x + (j.val : ZMod L))) 1
    simp only [ZMod.val_zero, pow_zero, Nat.div_one, zero_add, ZMod.natCast_zmod_val] at e0
    simp only [ZMod.val_one, pow_one, ZMod.natCast_zmod_val] at e1
    rw [ZMod.natCast_zmod_val, e0, e1, add_comm] at h1
    exact hadj _ _ h1
  · have hpow : ∀ (k : ℕ) (w : ZMod L → Fin n),
        field η T sh (fun j : ZMod L => w (j + k)) = η ^ k * field η T sh w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro w
        rw [show (fun j : ZMod L => w (j + ((k + 1 : ℕ) : ZMod L))) =
          fun j => (fun x => w (x + k)) (j + 1) from funext fun j => by push_cast; congr 1; ring]
        exact (hrot fun x => w (x + k)).trans (by rw [ih, pow_succ]; ring)
    set l' : ZMod L → Fin n := fun j => l (j + t) with hl'
    have hupd : ∀ b, field η T sh (Function.update l' 0 b) =
        η ^ t.val * field η T sh (Function.update l t b) := by
      intro b
      rw [← hpow]
      congr 1
      funext j
      rw [ZMod.natCast_zmod_val, hl']
      by_cases hj : j = 0
      · subst hj; simp
      · rw [Function.update_of_ne hj, Function.update_of_ne (by simpa using hj)]
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero t.val hη)
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun b _ => hupd b]
    by_cases hall : ∀ b, field η T sh (Function.update l' 0 b) = 0
    · exact Finset.sum_eq_zero fun b _ => hall b
    push Not at hall
    obtain ⟨b₀, hb₀⟩ := hall
    obtain ⟨i, hi, c, hc, hcode⟩ := hhit _ hb₀ 0
    simp only [Nat.cast_zero, add_zero] at hcode
    obtain ⟨-, -, h3⟩ := check_iterate L c (h c hc) i hi
    rw [hcode] at h3
    have hd1 := digit_eq (Function.update l' 0 b₀) 1
    have hd2 := digit_eq (Function.update l' 0 b₀) (-1 : ZMod L)
    rw [ZMod.val_one, pow_one, Function.update_of_ne one_ne_zero] at hd1
    rw [Function.update_of_ne (neg_ne_zero.mpr one_ne_zero),
      show (-1 : ZMod L).val = L - 1 by
        obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
        rw [ZMod.val_neg_one, Nat.add_sub_cancel]] at hd2
    have hsum := h3 (by
      rw [hd1, hd2, hl']
      simp only [show (-1 : ZMod L) + t = t - 1 by ring, add_comm (1 : ZMod L) t, ht])
    have e : ∀ b : Fin n, field η T sh (Function.update l' 0 b) =
        eval η (value n L T sh L (setFirst n (code n (digits (Function.update l' 0 b₀))) b.val)) :=
      fun b => by rw [field, ← code_update, Function.update_idem]
    rw [Finset.sum_congr rfl fun b _ => e b]
    have := congrArg (eval η) hsum
    rw [eval_sum, eval_zero, List.map_map] at this
    rw [← this, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      ← Fin.sum_univ_eq_sum_range]
    rfl

end WalkTable

end Subfactor
