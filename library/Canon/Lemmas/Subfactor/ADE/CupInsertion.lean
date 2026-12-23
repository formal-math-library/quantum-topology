import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Cup insertions of a cap-free rotation eigenfunction on closed walks

Let a finite graph carry a positive weight `μ` with eigenvalue `β`, and let `g` be a function on
the closed walks of length `n` that is killed by every cap and is an eigenfunction of the cyclic
rotation, with eigenvalue `η`.  Inserting a cup at one of the `n + 2` cyclic positions gives
`n + 2` functions `ins i` on the closed walks of length `n + 2`.  The projection `cupCap J` at the
position `J` sends `ins J` to `β • ins J`, its two neighbours to `η • ins J` and `η⁻¹ • ins J`,
and the others to zero, so that for `β + η c + (η c)⁻¹ = 0` and `c ^ (n + 2) = 1` the combination
`∑ i, c ^ i • ins i` is killed by all of them.  As the weight is positive this combination is
zero (`CupInsertion.sum_pow_smul_ins_eq_zero`).  Consequently, when `ε` is a unit scalar with
`β + ε ^ 2 + ε⁻¹ ^ 2 = 0` and `η ε ^ (n + 2) = -1`, a strand is pulled through `g` by the
operators `ε + ε⁻¹ • cupCap J` (`CupInsertion.ladder_eq`).
-/

open Finset
open scoped ComplexConjugate

namespace Subfactor

namespace CupInsertion

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
  (μ : V → ℝ) {n : ℕ} [NeZero n]

/-- A closed walk of length `m`, as a function on `ZMod m`. -/
def IsClosedWalk {m : ℕ} (M : ZMod m → V) : Prop :=
  ∀ i, adj (M i) (M (i + 1))

/-- Being a closed walk is decidable. -/
instance {m : ℕ} [NeZero m] (M : ZMod m → V) : Decidable (IsClosedWalk adj M) :=
  inferInstanceAs (Decidable (∀ i, adj (M i) (M (i + 1))))

/-- A function on the closed walks of length `n` that every cap kills and that is an
eigenfunction of the rotation. -/
structure IsCapFree (g : (ZMod n → V) → ℂ) (η : ℂ) : Prop where
  /-- The function vanishes off the closed walks. -/
  supp : ∀ l, g l ≠ 0 → IsClosedWalk adj l
  /-- Every cap kills the function. -/
  cap : ∀ l t, l (t - 1) = l (t + 1) → ∑ b, g (Function.update l t b) = 0
  /-- The rotation multiplies the function by the eigenvalue. -/
  rot : ∀ l, g (fun j => l (j + 1)) = η * g l

/-- The sequence of length `n` left by deleting the positions `i` and `i - 1`, read from the
position `i + 1`. -/
def del (i : ZMod (n + 2)) (M : ZMod (n + 2) → V) : ZMod n → V :=
  fun j => M (i + 1 + (j.val : ZMod (n + 2)))

/-- The function `g` with a cup inserted at the position `i`. -/
def ins (g : (ZMod n → V) → ℂ) (i : ZMod (n + 2)) (M : ZMod (n + 2) → V) : ℂ :=
  if IsClosedWalk adj M ∧ M (i - 1) = M (i + 1) then (μ (M i) : ℂ) * g (del i M) else 0

/-- The cap followed by the cup at the position `J`. -/
noncomputable def cupCap (J : ZMod (n + 2)) (f : (ZMod (n + 2) → V) → ℂ)
    (M : ZMod (n + 2) → V) : ℂ :=
  if IsClosedWalk adj M ∧ M (J - 1) = M (J + 1) then
    ((μ (M J) / μ (M (J - 1)) : ℝ) : ℂ) * ∑ b, f (Function.update M J b) else 0

variable {adj μ}

omit [Fintype V] [DecidableEq V] [DecidableRel adj] [NeZero n] in
/-- Natural numbers below the modulus are distinct in `ZMod`. -/
theorem natCast_inj_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (h : (a : ZMod m) = b) :
    a = b := by
  have : NeZero m := ⟨by omega⟩
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

omit [Fintype V] [DecidableEq V] [DecidableRel adj] in
/-- Deleting after a change outside the deleted positions. -/
theorem del_update {i : ZMod (n + 2)} {s : ZMod n} {J : ZMod (n + 2)}
    (hJ : i + 1 + (s.val : ZMod (n + 2)) = J) (M : ZMod (n + 2) → V) (b : V) :
    del i (Function.update M J b) = Function.update (del i M) s b := by
  funext j
  by_cases hj : j = s
  · subst hj
    rw [Function.update_self, del, hJ, Function.update_self]
  · rw [Function.update_of_ne hj, del, del, Function.update_of_ne]
    intro h
    apply hj
    have h1 : (j.val : ZMod (n + 2)) = s.val := by
      have := h.trans hJ.symm
      exact add_left_cancel this
    have hj' := ZMod.val_lt j
    have hs' := ZMod.val_lt s
    exact ZMod.val_injective n (natCast_inj_of_lt (by omega) (by omega) h1)

omit [NeZero n] in
/-- In `ZMod (n + 2)` the number `n + 2` is zero. -/
theorem cast_add_two_eq_zero : (n : ZMod (n + 2)) + 2 = 0 := by
  have := ZMod.natCast_self (n + 2)
  push_cast at this
  exact this

section

variable {g : (ZMod n → V) → ℂ} {η : ℂ}
variable (hadj : ∀ {a b}, adj a b → adj b a) (hμ : ∀ a, 0 < μ a)

omit [Fintype V] [DecidableEq V] [DecidableRel adj] [NeZero n] in
include hadj in
/-- A walk stays a walk after a backtrack is changed exactly when the new vertex is adjacent to
its neighbour. -/
theorem isClosedWalk_update {M : ZMod (n + 2) → V} (hM : IsClosedWalk adj M) {J : ZMod (n + 2)}
    (hJ : M (J - 1) = M (J + 1)) (b : V) :
    IsClosedWalk adj (Function.update M J b) ↔ adj b (M (J - 1)) := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have h1 : J - 1 ≠ J := fun h => one_ne_zero (sub_eq_self.mp h)
  constructor
  · intro h
    have h' := h (J - 1)
    rw [sub_add_cancel, Function.update_self, Function.update_of_ne h1] at h'
    exact hadj h'
  · intro hb i
    by_cases hi : i = J
    · subst hi
      rw [Function.update_self, Function.update_of_ne (fun h => one_ne_zero (add_eq_left.mp h)), ← hJ]
      exact hb
    · by_cases hi' : i + 1 = J
      · have hi'' : i = J - 1 := eq_sub_of_add_eq hi'
        rw [hi', Function.update_self, Function.update_of_ne hi, hi'']
        exact hadj hb
      · rw [Function.update_of_ne hi, Function.update_of_ne hi']
        exact hM i

include hadj hμ in
/-- The projection at the position of the cup multiplies by the eigenvalue. -/
theorem cupCap_ins_self {β : ℝ} (hβ : ∀ a, ∑ b, (if adj a b then μ b else 0) = β * μ a)
    (J : ZMod (n + 2)) : cupCap adj μ J (ins adj μ g J) = fun M => (β : ℂ) * ins adj μ g J M := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  funext M
  by_cases hM : IsClosedWalk adj M ∧ M (J - 1) = M (J + 1)
  · have hdel : ∀ b, del J (Function.update M J b) = del J M := by
      intro b
      funext j
      refine Function.update_of_ne (fun h => ?_) _ _
      have hj := ZMod.val_lt j
      have h1 : ((1 + j.val : ℕ) : ZMod (n + 2)) = (0 : ℕ) := by
        have : J + ((1 : ZMod (n + 2)) + j.val) = J + 0 := by rw [← add_assoc, h, add_zero]
        simpa using add_left_cancel this
      exact absurd (natCast_inj_of_lt (by omega) (by omega) h1) (by omega)
    have hterm : ∀ b, ins adj μ g J (Function.update M J b) =
        (((if adj (M (J - 1)) b then μ b else 0 : ℝ)) : ℂ) * g (del J M) := by
      intro b
      rw [ins, hdel, Function.update_of_ne (fun h => one_ne_zero (sub_eq_self.mp h)),
        Function.update_of_ne (fun h => one_ne_zero (add_eq_left.mp h)), Function.update_self]
      simp only [hM.2, and_true, isClosedWalk_update hadj hM.1 hM.2]
      by_cases hb : adj b (M (J + 1))
      · rw [if_pos hb, if_pos (hadj hb)]
      · rw [if_neg hb, if_neg fun h => hb (hadj h)]
        simp
    rw [cupCap, if_pos hM, ins, if_pos hM]
    simp only [hterm]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hβ]
    push_cast
    have : (μ (M (J - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ _).ne'
    field_simp
  · simp [cupCap, ins, hM]

include hμ hadj in
/-- The projection sends the cup one place later to the rotated cup. -/
theorem cupCap_ins_succ (hg : IsCapFree adj g η) (J : ZMod (n + 2)) :
    cupCap adj μ J (ins adj μ g (J + 1)) = fun M => η * ins adj μ g J M := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  funext M
  by_cases hM : IsClosedWalk adj M ∧ M (J - 1) = M (J + 1)
  · have h2 : J + 1 + 1 ≠ J := by
      intro h
      have h' : J + ((2 : ℕ) : ZMod (n + 2)) = J + ((0 : ℕ) : ZMod (n + 2)) := by
        push_cast
        rw [add_zero, show (2 : ZMod (n + 2)) = 1 + 1 by norm_num, ← add_assoc, h]
      have := natCast_inj_of_lt (by have := NeZero.ne n; omega) (by omega) (add_left_cancel h')
      omega
    have hdel : ∀ b, del (J + 1) (Function.update M J b) = del (J + 1) M := by
      intro b
      funext j
      refine Function.update_of_ne (fun h => ?_) _ _
      have hj := ZMod.val_lt j
      have h1 : ((2 + j.val : ℕ) : ZMod (n + 2)) = (0 : ℕ) := by
        have : J + ((2 : ZMod (n + 2)) + j.val) = J + 0 := by
          rw [add_zero]
          refine Eq.trans ?_ h
          ring
        simpa using add_left_cancel this
      exact absurd (natCast_inj_of_lt (by omega) (by omega) h1) (by omega)
    have hb0 : adj (M (J + 1 + 1)) (M (J - 1)) := by
      rw [hM.2]
      exact hadj (hM.1 (J + 1))
    have hterm : ∀ b, ins adj μ g (J + 1) (Function.update M J b) =
        if b = M (J + 1 + 1) then (μ (M (J + 1)) : ℂ) * g (del (J + 1) M) else 0 := by
      intro b
      rw [ins, hdel, add_sub_cancel_right, Function.update_self,
        Function.update_of_ne h2, Function.update_of_ne (fun h => one_ne_zero (add_eq_left.mp h))]
      by_cases hb : b = M (J + 1 + 1)
      · rw [if_pos hb, if_pos ⟨(isClosedWalk_update hadj hM.1 hM.2 b).2 (hb ▸ hb0), hb⟩]
      · rw [if_neg hb, if_neg fun h => hb h.2]
    have hrel : del (J + 1) M = fun j => del J M (j + 1) := by
      funext j
      have hj := ZMod.val_lt j
      simp only [del]
      rcases Nat.lt_or_ge (j.val + 1) n with h | h
      · have hv : (j + 1).val = j.val + 1 := by
          have : Fact (1 < n) := ⟨by omega⟩
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
        rw [hv]
        push_cast
        congr 1
        ring
      · have hv : j.val + 1 = n := by omega
        have h0 : (j + 1).val = 0 := by
          have : ((j.val + 1 : ℕ) : ZMod n) = 0 := by rw [hv]; exact ZMod.natCast_self n
          push_cast [ZMod.natCast_val, ZMod.cast_id] at this
          rw [this, ZMod.val_zero]
        have hv' : (j.val : ZMod (n + 2)) + 1 = n := by exact_mod_cast congrArg _ hv
        rw [h0, Nat.cast_zero, add_zero, ← hM.2]
        congr 1
        linear_combination hv' + cast_add_two_eq_zero (n := n)
    rw [cupCap, if_pos hM]
    simp only [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (M (J + 1 + 1)), if_pos (Finset.mem_univ _), hrel, hg.rot,
      ins, if_pos hM, hM.2]
    push_cast
    have : (μ (M (J + 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ _).ne'
    field_simp
  · simp [cupCap, ins, hM]

include hμ hadj in
/-- The projection sends the cup one place earlier to the cup rotated backwards. -/
theorem cupCap_ins_pred (hg : IsCapFree adj g η) (hη : η ≠ 0) (J : ZMod (n + 2)) :
    cupCap adj μ J (ins adj μ g (J - 1)) = fun M => η⁻¹ * ins adj μ g J M := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  funext M
  by_cases hM : IsClosedWalk adj M ∧ M (J - 1) = M (J + 1)
  · have h2 : J - 1 - 1 ≠ J := by
      intro h
      have h' : J - ((2 : ℕ) : ZMod (n + 2)) = J - ((0 : ℕ) : ZMod (n + 2)) := by
        push_cast
        rw [sub_zero, show (2 : ZMod (n + 2)) = 1 + 1 by norm_num, ← sub_sub, h]
      have := natCast_inj_of_lt (by have := NeZero.ne n; omega) (by omega) (sub_right_injective h')
      omega
    have hb0 : adj (M (J - 1 - 1)) (M (J - 1)) := by
      have := hM.1 (J - 1 - 1)
      rwa [sub_add_cancel] at this
    have hrel : del J M = fun j => del (J - 1) (Function.update M J (M (J - 1 - 1))) (j + 1) := by
      funext j
      have hj := ZMod.val_lt j
      simp only [del, sub_add_cancel]
      rcases Nat.lt_or_ge (j.val + 1) n with h | h
      · have hv : (j + 1).val = j.val + 1 := by
          have : Fact (1 < n) := ⟨by omega⟩
          rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt h]
        rw [hv, Function.update_of_ne]
        · push_cast
          congr 1
          ring
        · intro h'
          have h1 : ((j.val + 1 : ℕ) : ZMod (n + 2)) = (0 : ℕ) := by
            have : J + ((j.val + 1 : ℕ) : ZMod (n + 2)) = J + 0 := by rw [add_zero]; exact h'
            simpa using add_left_cancel this
          exact absurd (natCast_inj_of_lt (by omega) (by omega) h1) (by omega)
      · have hv : j.val + 1 = n := by omega
        have h0 : (j + 1).val = 0 := by
          have : ((j.val + 1 : ℕ) : ZMod n) = 0 := by rw [hv]; exact ZMod.natCast_self n
          push_cast [ZMod.natCast_val, ZMod.cast_id] at this
          rw [this, ZMod.val_zero]
        have hv' : (j.val : ZMod (n + 2)) + 1 = n := by exact_mod_cast congrArg _ hv
        rw [h0, Nat.cast_zero, add_zero, Function.update_self]
        congr 1
        linear_combination hv' + cast_add_two_eq_zero (n := n)
    have hterm : ∀ b, ins adj μ g (J - 1) (Function.update M J b) =
        if b = M (J - 1 - 1) then
          (μ (M (J - 1)) : ℂ) * g (del (J - 1) (Function.update M J b)) else 0 := by
      intro b
      rw [ins, sub_add_cancel, Function.update_self, Function.update_of_ne h2,
        Function.update_of_ne (fun h => one_ne_zero (sub_eq_self.mp h))]
      by_cases hb : b = M (J - 1 - 1)
      · rw [if_pos hb, if_pos ⟨(isClosedWalk_update hadj hM.1 hM.2 b).2 (hb ▸ hb0), hb.symm⟩]
      · rw [if_neg hb, if_neg fun h => hb h.2.symm]
    rw [cupCap, if_pos hM]
    simp only [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (M (J - 1 - 1)), if_pos (Finset.mem_univ _), ins, if_pos hM,
      hrel, hg.rot]
    push_cast
    have : (μ (M (J - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ _).ne'
    field_simp
  · simp [cupCap, ins, hM]

include hadj in
/-- The projection kills a cup that it does not touch. -/
theorem cupCap_ins_other (hg : IsCapFree adj g η) {i J : ZMod (n + 2)} (h₀ : i ≠ J)
    (h₁ : i ≠ J + 1) (h₂ : i ≠ J - 1) : cupCap adj μ J (ins adj μ g i) = 0 := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  funext M
  by_cases hM : IsClosedWalk adj M ∧ M (J - 1) = M (J + 1)
  · obtain ⟨s, hs1, hsn, hsJ⟩ : ∃ s : ℕ, 1 ≤ s ∧ s < n ∧ i + 1 + (s : ZMod (n + 2)) = J := by
      refine ⟨(J - i - 1).val, ?_, ?_, by rw [ZMod.natCast_zmod_val]; ring⟩
      · rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
        exact fun h => h₂ (by linear_combination -h)
      · have hlt := ZMod.val_lt (J - i - 1)
        have hv := ZMod.natCast_zmod_val (J - i - 1)
        rcases Nat.lt_or_ge (J - i - 1).val n with h | h
        · exact h
        · exfalso
          rcases (by omega : (J - i - 1).val = n ∨ (J - i - 1).val = n + 1) with h' | h' <;>
            rw [h'] at hv <;> push_cast at hv
          · exact h₁ (by linear_combination hv - cast_add_two_eq_zero (n := n))
          · exact h₀ (by linear_combination hv - cast_add_two_eq_zero (n := n))
    by_cases hδ : M (i - 1) = M (i + 1)
    · have hi₁ : i - 1 ≠ J := fun h => h₁ (sub_eq_iff_eq_add.mp h)
      have hi₂ : i + 1 ≠ J := fun h => h₂ (eq_sub_of_add_eq h)
      have hval : ((s : ZMod n)).val = s := ZMod.val_natCast_of_lt hsn
      have hupd : ∀ b, del i (Function.update M J b) =
          Function.update (del i M) (s : ZMod n) b := fun b =>
        del_update (by rw [hval]; exact hsJ) M b
      have hl : del i M ((s : ZMod n) - 1) = M (J - 1) := by
        have e : ((s : ZMod n) - 1) = ((s - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub hs1, Nat.cast_one]
        rw [del, e, ZMod.val_natCast_of_lt (by omega), Nat.cast_sub hs1, Nat.cast_one, ← hsJ]
        congr 1
        ring
      have hr : del i M ((s : ZMod n) + 1) = M (J + 1) := by
        rcases Nat.lt_or_ge (s + 1) n with h | h
        · have e : ((s : ZMod n) + 1) = ((s + 1 : ℕ) : ZMod n) := by push_cast; rfl
          rw [del, e, ZMod.val_natCast_of_lt h, ← hsJ]
          push_cast
          congr 1
          ring
        · have hv : s + 1 = n := by omega
          have e : ((s : ZMod n) + 1) = 0 := by
            have h0 : ((s + 1 : ℕ) : ZMod n) = 0 := by rw [hv]; exact ZMod.natCast_self n
            exact_mod_cast h0
          have hv' : (s : ZMod (n + 2)) + 1 = n := by exact_mod_cast congrArg _ hv
          rw [del, e, ZMod.val_zero, Nat.cast_zero, add_zero, ← hδ, ← hsJ]
          congr 1
          linear_combination -(hv' + cast_add_two_eq_zero (n := n))
      have hcap := hg.cap (del i M) (s : ZMod n) (by rw [hl, hr, hM.2])
      have hterm : ∀ b, ins adj μ g i (Function.update M J b) =
          (μ (M i) : ℂ) * g (Function.update (del i M) (s : ZMod n) b) := by
        intro b
        rw [ins, hupd, Function.update_of_ne h₀, Function.update_of_ne hi₁,
          Function.update_of_ne hi₂]
        by_cases hw : IsClosedWalk adj (Function.update M J b)
        · rw [if_pos ⟨hw, hδ⟩]
        · rw [if_neg fun h => hw h.1]
          by_cases hz : g (Function.update (del i M) (s : ZMod n) b) = 0
          · rw [hz, mul_zero]
          · exfalso
            have h' := hg.supp _ hz ((s : ZMod n) - 1)
            have hne : ((s : ZMod n) - 1) ≠ (s : ZMod n) := by
              intro h
              have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using sub_eq_self.mp h
              rw [ZMod.natCast_eq_zero_iff] at h1
              have := Nat.le_of_dvd one_pos h1
              omega
            rw [sub_add_cancel, Function.update_self, Function.update_of_ne hne, hl] at h'
            exact hw ((isClosedWalk_update hadj hM.1 hM.2 b).2 (hadj h'))
      rw [cupCap, if_pos hM]
      simp only [hterm]
      rw [← Finset.mul_sum, hcap, mul_zero, mul_zero]
      rfl
    · have hterm : ∀ b, ins adj μ g i (Function.update M J b) = 0 := by
        intro b
        rw [ins, Function.update_of_ne (fun h => h₁ (sub_eq_iff_eq_add.mp h)),
          Function.update_of_ne (fun h => h₂ (eq_sub_of_add_eq h)), if_neg fun h => hδ h.2]
      simp [cupCap, hterm]
  · simp [cupCap, hM]

omit [NeZero n] in
/-- The projection is linear. -/
theorem cupCap_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → (ZMod (n + 2) → V) → ℂ) (J : ZMod (n + 2)) (M : ZMod (n + 2) → V) :
    cupCap adj μ J (fun M' => ∑ i ∈ s, c i * f i M') M =
      ∑ i ∈ s, c i * cupCap adj μ J (f i) M := by
  by_cases hM : IsClosedWalk adj M ∧ M (J - 1) = M (J + 1)
  · simp only [cupCap, if_pos hM]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    ring
  · simp only [cupCap, if_neg hM, mul_zero, Finset.sum_const_zero]


omit [DecidableEq V] [NeZero n] in
/-- A function whose sum over the values at one place vanishes for every choice of the values at
the other places has sum zero. -/
theorem sum_eq_zero_of_sum_update (i : ZMod (n + 2)) (F : (ZMod (n + 2) → V) → ℂ)
    (h : ∀ M, ∑ b, F (Function.update M i b) = 0) : ∑ M, F M = 0 := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i V).symm F, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases isEmpty_or_nonempty V with hV | ⟨⟨b₀⟩⟩
  · exact Finset.sum_eq_zero fun b _ => (hV.false b).elim
  · rw [← h ((Equiv.funSplitAt i V).symm (b₀, r))]
    refine Finset.sum_congr rfl fun b _ => congrArg F ?_
    funext j
    by_cases hj : j = i
    · subst hj
      simp [Equiv.funSplitAt]
    · simp [Equiv.funSplitAt, hj]

include hμ in
/-- A combination of cup insertions that every projection kills is orthogonal to every cup
insertion, for the inner product with the inverse of the product of the weights. -/
theorem sum_conj_ins_mul_eq_zero {x : (ZMod (n + 2) → V) → ℂ}
    (hx : ∀ M, ¬ IsClosedWalk adj M → x M = 0) (i : ZMod (n + 2))
    (hxi : cupCap adj μ i x = 0) :
    ∑ M, conj (ins adj μ g i M) * x M / ((∏ t, μ (M t) : ℝ) : ℂ) = 0 := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have hi₁ : i - 1 ≠ i := fun h => one_ne_zero (sub_eq_self.mp h)
  have hi₂ : i + 1 ≠ i := fun h => one_ne_zero (add_eq_left.mp h)
  refine sum_eq_zero_of_sum_update i _ fun M => ?_
  by_cases hδ : M (i - 1) = M (i + 1)
  · by_cases hex : ∃ b, IsClosedWalk adj (Function.update M i b)
    · obtain ⟨b₁, hb₁⟩ := hex
      have h0 := congrFun hxi (Function.update M i b₁)
      rw [cupCap, Function.update_of_ne hi₁, Function.update_of_ne hi₂, if_pos ⟨hb₁, hδ⟩] at h0
      simp only [Function.update_idem, Pi.zero_apply] at h0
      have hsum : ∑ b, x (Function.update M i b) = 0 := by
        refine (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr ?_)
        exact (div_pos (hμ _) (hμ _)).ne'
      have hdel : ∀ b, del i (Function.update M i b) = del i M := by
        intro b
        funext j
        refine Function.update_of_ne (fun h => ?_) _ _
        have hj := ZMod.val_lt j
        have h1 : ((1 + j.val : ℕ) : ZMod (n + 2)) = (0 : ℕ) := by
          have : i + ((1 : ZMod (n + 2)) + j.val) = i + 0 := by rw [← add_assoc, h, add_zero]
          simpa using add_left_cancel this
        exact absurd (natCast_inj_of_lt (by omega) (by omega) h1) (by omega)
      have key : ∀ b, conj (ins adj μ g i (Function.update M i b)) * x (Function.update M i b) /
            ((∏ t, μ (Function.update M i b t) : ℝ) : ℂ) =
          conj (g (del i M)) / ((∏ t ∈ Finset.univ.erase i, μ (M t) : ℝ) : ℂ) *
            x (Function.update M i b) := by
        intro b
        by_cases hw : IsClosedWalk adj (Function.update M i b)
        · have hp : ∏ t, μ (Function.update M i b t) =
              μ b * ∏ t ∈ Finset.univ.erase i, μ (M t) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun t ht => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
          have h1 : (μ b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ b).ne'
          rw [hp, ins, Function.update_of_ne hi₁, Function.update_of_ne hi₂,
            Function.update_self, if_pos ⟨hw, hδ⟩, hdel, map_mul, Complex.conj_ofReal,
            Complex.ofReal_mul]
          field_simp
        · rw [hx _ hw, mul_zero, mul_zero, zero_div]
      simp only [key]
      rw [← Finset.mul_sum, hsum, mul_zero]
    · refine Finset.sum_eq_zero fun b _ => ?_
      rw [hx _ fun h => hex ⟨b, h⟩, mul_zero, zero_div]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ins, Function.update_of_ne hi₁, Function.update_of_ne hi₂, if_neg fun h => hδ h.2,
      map_zero, zero_mul, zero_div]

include hadj hμ in
/-- **The linear relation between the cup insertions.** If `c` is an `(n + 2)`-th root of unity
with `β + η c + (η c)⁻¹ = 0`, then `∑ i, c ^ i • ins i = 0`. -/
theorem sum_pow_smul_ins_eq_zero (hg : IsCapFree adj g η) {β : ℝ}
    (hβ : ∀ a, ∑ b, (if adj a b then μ b else 0) = β * μ a) {c : ℂ} (hc : c ^ (n + 2) = 1)
    (hη : η ≠ 0) (hrel : (β : ℂ) + η * c + (η * c)⁻¹ = 0) (M : ZMod (n + 2) → V) :
    ∑ i : ZMod (n + 2), c ^ i.val * ins adj μ g i M = 0 := by
  have : Fact (1 < n + 2) := ⟨by omega⟩
  have hc0 : c ≠ 0 := fun h => by
    rw [h, zero_pow (by omega)] at hc
    exact zero_ne_one hc
  have hsucc : ∀ i : ZMod (n + 2), c ^ (i + 1).val = c * c ^ i.val := by
    intro i
    rw [ZMod.val_add, ZMod.val_one, ← pow_eq_pow_mod _ hc, pow_succ']
  have hpred : ∀ i : ZMod (n + 2), c ^ (i - 1).val = c⁻¹ * c ^ i.val := by
    intro i
    have := hsucc (i - 1)
    rw [sub_add_cancel] at this
    rw [this, inv_mul_cancel_left₀ hc0]
  let x : (ZMod (n + 2) → V) → ℂ := fun M => ∑ i, c ^ i.val * ins adj μ g i M
  have hxw : ∀ M, ¬ IsClosedWalk adj M → x M = 0 := fun M hM =>
    Finset.sum_eq_zero fun i _ => by rw [ins, if_neg fun h => hM h.1, mul_zero]
  have hxk : ∀ J, cupCap adj μ J x = 0 := by
    intro J
    funext M
    rw [cupCap_sum_mul]
    have h1 : J + 1 ≠ J := fun h => one_ne_zero (add_eq_left.mp h)
    have h2 : J - 1 ≠ J := fun h => one_ne_zero (sub_eq_self.mp h)
    have h3 : J + 1 ≠ J - 1 := fun h => by
      have h' : ((2 : ℕ) : ZMod (n + 2)) = (0 : ℕ) := by
        push_cast
        linear_combination h
      have hn := NeZero.ne n
      exact absurd (natCast_inj_of_lt (by omega) (by omega) h') (by omega)
    rw [← Finset.sum_subset (Finset.subset_univ ({J, J + 1, J - 1} : Finset (ZMod (n + 2))))
      (fun i _ hi => ?_)]
    · rw [Finset.sum_insert (by simp [h1.symm, h2.symm]), Finset.sum_pair h3,
        cupCap_ins_self hadj hμ hβ, cupCap_ins_succ hadj hμ hg, cupCap_ins_pred hadj hμ hg hη,
        hsucc, hpred, Pi.zero_apply]
      rw [mul_inv] at hrel
      linear_combination (c ^ J.val * ins adj μ g J M) * hrel
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [cupCap_ins_other hadj hg hi.1 hi.2.1 hi.2.2, Pi.zero_apply, mul_zero]
  have horth : ∑ M, conj (x M) * x M / ((∏ t, μ (M t) : ℝ) : ℂ) = 0 := by
    have h1 : ∀ M, conj (x M) * x M / ((∏ t, μ (M t) : ℝ) : ℂ) =
        ∑ i, conj (c ^ i.val) * (conj (ins adj μ g i M) * x M / ((∏ t, μ (M t) : ℝ) : ℂ)) := by
      intro M
      simp only [div_eq_mul_inv]
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, sum_conj_ins_mul_eq_zero hμ hxw i (hxk i), mul_zero]
  have hre : ∑ M, Complex.normSq (x M) / ∏ t, μ (M t) = 0 := by
    have h2 : ∀ M, conj (x M) * x M / ((∏ t, μ (M t) : ℝ) : ℂ) =
        ((Complex.normSq (x M) / ∏ t, μ (M t) : ℝ) : ℂ) := fun M => by
      rw [Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
    simp only [h2, ← Complex.ofReal_sum] at horth
    exact_mod_cast horth
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun M _ =>
    div_nonneg (Complex.normSq_nonneg _) (Finset.prod_nonneg fun t _ => (hμ _).le)).mp hre M
    (Finset.mem_univ M)
  rcases div_eq_zero_iff.mp h with h' | h'
  · exact Complex.normSq_eq_zero.mp h'
  · exact absurd h' (Finset.prod_pos fun t _ => hμ _).ne'

variable (adj μ) in
/-- The function obtained by pulling a strand through the first `j` places of a closed walk, from
the cup at the position `1`. -/
noncomputable def ladder (g : (ZMod n → V) → ℂ) (ε : ℂ) : ℕ → (ZMod (n + 2) → V) → ℂ
  | 0 => ins adj μ g 1
  | j + 1 => fun M =>
      ε * ladder g ε j M + ε⁻¹ * cupCap adj μ ((j : ZMod (n + 2)) + 2) (ladder g ε j) M

include hadj hμ in
/-- The partial ladders are combinations of consecutive cup insertions. -/
theorem ladder_eq_sum (hg : IsCapFree adj g η) (hη : η ≠ 0) {ε : ℂ} (hε : ε ≠ 0) :
    ∀ j ≤ n, ladder adj μ g ε j = fun M => ∑ t ∈ Finset.range (j + 1),
      (ε ^ (j - t) * (ε⁻¹ * η⁻¹) ^ t) * ins adj μ g ((t : ZMod (n + 2)) + 1) M
  | 0, _ => by
    funext M
    simp [ladder]
  | j + 1, hj => by
    funext M
    rw [ladder]
    have ih := ladder_eq_sum hg hη hε j (by omega)
    rw [ih]
    simp only [cupCap_sum_mul]
    have hcap : ∀ t ∈ Finset.range j,
        cupCap adj μ ((j : ZMod (n + 2)) + 2) (ins adj μ g ((t : ZMod (n + 2)) + 1)) M = 0 := by
      intro t ht
      have htj := Finset.mem_range.mp ht
      have hne : ∀ a b : ℕ, a < n + 2 → b < n + 2 → a ≠ b → (a : ZMod (n + 2)) ≠ b :=
        fun a b ha hb hab h => hab (natCast_inj_of_lt ha hb h)
      rw [cupCap_ins_other hadj hg, Pi.zero_apply]
      · intro h
        refine hne (t + 1) (j + 2) (by omega) (by omega) (by omega) ?_
        push_cast
        exact h
      · intro h
        rcases Nat.lt_or_ge (j + 3) (n + 2) with h' | h'
        · refine hne (t + 1) (j + 3) (by omega) h' (by omega) ?_
          push_cast
          linear_combination h
        · refine hne (t + 1) 0 (by omega) (by omega) (by omega) ?_
          have hjn : ((j + 1 : ℕ) : ZMod (n + 2)) = (n : ZMod (n + 2)) := by
            rw [show j + 1 = n by omega]
          push_cast at hjn ⊢
          linear_combination h + hjn + cast_add_two_eq_zero (n := n)
      · intro h
        refine hne (t + 1) (j + 1) (by omega) (by omega) (by omega) ?_
        push_cast
        linear_combination h
    have hlast : cupCap adj μ ((j : ZMod (n + 2)) + 2) (ins adj μ g ((j : ZMod (n + 2)) + 1)) M =
        η⁻¹ * ins adj μ g ((j : ZMod (n + 2)) + 2) M := by
      have := congrFun (cupCap_ins_pred hadj hμ hg hη ((j : ZMod (n + 2)) + 2)) M
      rwa [show ((j : ZMod (n + 2)) + 2 - 1) = (j : ZMod (n + 2)) + 1 by ring] at this
    have hzero : ∑ t ∈ Finset.range (j + 1), ε ^ (j - t) * (ε⁻¹ * η⁻¹) ^ t *
          cupCap adj μ ((j : ZMod (n + 2)) + 2) (ins adj μ g ((t : ZMod (n + 2)) + 1)) M =
        (ε⁻¹ * η⁻¹) ^ j * η⁻¹ * ins adj μ g ((j : ZMod (n + 2)) + 2) M := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun t ht => by rw [hcap t ht, mul_zero],
        zero_add, hlast, Nat.sub_self, pow_zero, one_mul, mul_assoc]
    rw [hzero, Finset.sum_range_succ (n := j + 1), Nat.sub_self, pow_zero, one_mul,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)), pow_succ']
      ring
    · push_cast
      rw [pow_succ, show (j : ZMod (n + 2)) + 1 + 1 = (j : ZMod (n + 2)) + 2 by ring]
      ring

include hadj hμ in
/-- **Pull-through.** For a scalar `ε` with `β + ε ^ 2 + ε⁻¹ ^ 2 = 0` and `η * ε ^ (n + 2) = -1`,
pulling the strand through all `n` places turns the cup at the position `1` into the cup at the
position `0`. -/
theorem ladder_eq (hg : IsCapFree adj g η) {β : ℝ}
    (hβ : ∀ a, ∑ b, (if adj a b then μ b else 0) = β * μ a) {ε : ℂ} (hε : ε ≠ 0)
    (hηn : η ^ n = 1) (hεη : η * ε ^ (n + 2) = -1)
    (hβε : (β : ℂ) + ε ^ 2 + (ε⁻¹) ^ 2 = 0) :
    ladder adj μ g ε n = ins adj μ g 0 := by
  have hη : η ≠ 0 := fun h => by simp [h] at hεη
  funext M
  set c : ℂ := ε⁻¹ * ε⁻¹ * η⁻¹ with hc_def
  have hc : c ^ (n + 2) = 1 := by
    have h1 : (ε ^ (n + 2)) ^ 2 * η ^ (n + 2) = 1 := by
      rw [pow_add η, hηn, one_mul, ← mul_pow, mul_comm (ε ^ (n + 2)), hεη]
      norm_num
    rw [hc_def, mul_pow, mul_pow, inv_pow, inv_pow]
    field_simp
    linear_combination -h1
  have hrel : (β : ℂ) + η * c + (η * c)⁻¹ = 0 := by
    have : η * c = ε⁻¹ ^ 2 := by
      rw [hc_def]
      field_simp
    rw [this, inv_pow, inv_inv]
    rw [inv_pow] at hβε
    linear_combination hβε
  have hsum := sum_pow_smul_ins_eq_zero hadj hμ hg hβ hc hη hrel M
  have hsplit : ∑ i : ZMod (n + 2), c ^ i.val * ins adj μ g i M =
      ins adj μ g 0 M +
        ∑ t ∈ Finset.range (n + 1), c ^ (t + 1) * ins adj μ g ((t : ZMod (n + 2)) + 1) M := by
    have h := Finset.sum_range_succ' (fun t => c ^ t * ins adj μ g (t : ZMod (n + 2)) M) (n + 1)
    simp only [Nat.cast_zero, pow_zero, one_mul, Nat.cast_add, Nat.cast_one] at h
    refine Eq.trans ?_ (h.trans (add_comm _ _))
    refine Finset.sum_nbij' (fun i => i.val) (fun t => (t : ZMod (n + 2)))
      (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)) (fun _ _ => Finset.mem_univ _)
      (fun i _ => ZMod.natCast_zmod_val i)
      (fun t ht => ZMod.val_natCast_of_lt (Finset.mem_range.mp ht))
      (fun i _ => by rw [ZMod.natCast_zmod_val])
  rw [ladder_eq_sum hadj hμ hg hη hε n le_rfl]
  rw [hsplit] at hsum
  have hκ : ε ^ n = -c := by
    rw [hc_def]
    field_simp
    linear_combination hεη
  have hterm : ∀ t ∈ Finset.range (n + 1), ε ^ (n - t) * (ε⁻¹ * η⁻¹) ^ t = -c ^ (t + 1) := by
    intro t ht
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    calc ε ^ (n - t) * (ε⁻¹ * η⁻¹) ^ t = ε ^ (n - t) * ε ^ t * c ^ t := by
          rw [hc_def, mul_assoc, ← mul_pow]
          congr 2
          field_simp
      _ = ε ^ n * c ^ t := by rw [← pow_add, Nat.sub_add_cancel htn]
      _ = -c ^ (t + 1) := by rw [hκ]; ring
  calc ∑ t ∈ Finset.range (n + 1), ε ^ (n - t) * (ε⁻¹ * η⁻¹) ^ t *
          ins adj μ g ((t : ZMod (n + 2)) + 1) M
      = -∑ t ∈ Finset.range (n + 1), c ^ (t + 1) * ins adj μ g ((t : ZMod (n + 2)) + 1) M := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t ht => by rw [hterm t ht, neg_mul]
    _ = ins adj μ g 0 M := by linear_combination -hsum

end

end CupInsertion

end Subfactor
