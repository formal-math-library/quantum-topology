import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination

/-!
# The sign of a non-crossing matching

A matching of the points `0, …, 2 n - 1` without crossings joins even points to odd ones and so
gives a permutation of `n` letters. Its sign is `-1` to the sum of the smaller ends of the pairs.
-/

namespace Canon.NoncrossingMatching

variable {n : ℕ}

/-- An involution without fixed points of the points below `2 n` whose pairs do not cross. -/
structure IsMatching (n : ℕ) (M : ℕ → ℕ) : Prop where
  mem : ∀ x < 2 * n, M x < 2 * n
  inv : ∀ x < 2 * n, M (M x) = x
  ne : ∀ x < 2 * n, M x ≠ x
  nested : ∀ x < 2 * n, ∀ y < 2 * n, x < y → y < M x → x < M y ∧ M y < M x

variable {M : ℕ → ℕ}

/-- The two ends of a pair have different parity. -/
theorem IsMatching.parity (h : IsMatching n M) {x : ℕ} (hx : x < 2 * n) :
    (M x + x) % 2 = 1 := by
  have key : ∀ x < 2 * n, x < M x → (M x + x) % 2 = 1 := by
    intro x hx hlt
    have hm := h.mem x hx
    have hsum : (∑ _y ∈ Finset.Ioo x (M x), (1 : ZMod 2)) = 0 := by
      refine Finset.sum_involution (fun y _ => M y) (fun _ _ => by decide) (fun y hy _ => ?_)
        (fun y hy => ?_) (fun y hy => ?_) <;> rw [Finset.mem_Ioo] at hy
      · exact h.ne y (by omega)
      · exact Finset.mem_Ioo.2 (h.nested x hx y (by omega) hy.1 hy.2)
      · exact h.inv y (by omega)
    rw [Finset.sum_const, nsmul_one, Nat.card_Ioo, ZMod.natCast_eq_zero_iff_even] at hsum
    obtain ⟨k, hk⟩ := hsum
    omega
  rcases lt_or_gt_of_ne (h.ne x hx) with hlt | hlt
  · have := key (M x) (h.mem x hx) (by rwa [h.inv x hx])
    rwa [h.inv x hx, Nat.add_comm] at this
  · exact key x hx hlt

/-- The sum of the smaller ends. -/
def startSum (n : ℕ) (M : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 * n), if x < M x then x else 0

/-- The sign of the permutation of a non-crossing matching. -/
theorem IsMatching.sign_eq (h : IsMatching n M) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i : Fin n, (π i : ℕ) = M (2 * i) / 2) :
    Equiv.Perm.sign π = (-1) ^ startSum n M := by
  induction hW : (∑ x ∈ Finset.range (2 * n), (M x - x)) using Nat.strong_induction_on
    generalizing M π with
  | _ W ih =>
  subst hW
  by_cases hfar : ∃ x < 2 * n, x + 1 < M x
  · obtain ⟨x, hx, hxc⟩ := hfar
    set c := M x with hcdef
    set d := M (x + 1) with hddef
    have hc : c < 2 * n := h.mem x hx
    obtain ⟨hd1, hd2⟩ := h.nested x hx (x + 1) (by omega) (by omega) hxc
    have hb : x + 1 < 2 * n := by omega
    have hdb : d ≠ x + 1 := h.ne _ hb
    have hMc : M c = x := h.inv x hx
    have hMd : M d = x + 1 := h.inv _ hb
    let M' : ℕ → ℕ := fun y =>
      if y = x then x + 1 else if y = x + 1 then x else if y = d then c else if y = c then d else M
        y
    have v1 : M' x = x + 1 := if_pos rfl
    have v2 : M' (x + 1) = x := by simp [M']
    have v3 : M' d = c := by simp [M', hdb, show d ≠ x by omega]
    have v4 : M' c = d := by
      simp [M', show c ≠ x by omega, show c ≠ x + 1 by omega, show c ≠ d by omega]
    have v : ∀ y, y ≠ x → y ≠ x + 1 → y ≠ d → y ≠ c → M' y = M y := fun y h1 h2 h3 h4 => by
      simp [M', h1, h2, h3, h4]
    have hout : ∀ y < 2 * n, y ≠ x → y ≠ x + 1 → y ≠ d → y ≠ c →
        M y ≠ x ∧ M y ≠ x + 1 ∧ M y ≠ d ∧ M y ≠ c := by
      intro y hy h1 h2 h3 h4
      have e := h.inv y hy
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e' <;> rw [e'] at e <;> omega
    have h' : IsMatching n M' := by
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy z hz => ?_⟩
      · have := h.mem y hy; simp only [M']; grind
      · by_cases e1 : y = x
        · simp [e1, v1, v2]
        by_cases e2 : y = x + 1
        · simp [e2, v2, v1]
        by_cases e3 : y = d
        · simp [e3, v3, v4]
        by_cases e4 : y = c
        · simp [e4, v4, v3]
        obtain ⟨a1, a2, a3, a4⟩ := hout y hy e1 e2 e3 e4
        rw [v y e1 e2 e3 e4, v _ a1 a2 a3 a4, h.inv y hy]
      · have := h.ne y hy; simp only [M']; grind
      · have a3 := h.nested y hy x hx
        have a4 := h.nested y hy (x + 1) hb
        have a5 := h.nested y hy d (h.mem _ hb)
        have a6 := h.nested y hy c hc
        have a7 := h.nested y hy z hz
        have a8 := h.nested x hx z hz
        have a9 := h.nested (x + 1) hb z hz
        rw [← hcdef] at a3 a8
        rw [← hddef] at a4 a9
        rw [hMd] at a5
        rw [hMc] at a6
        intro hyz hzy
        by_cases e1 : y = x
        · subst e1; rw [v1] at hzy; omega
        by_cases e2 : y = x + 1
        · subst e2; rw [v2] at hzy; omega
        by_cases e4 : y = c
        · subst e4; rw [v4] at hzy; omega
        by_cases f1 : z = x
        · subst f1
          by_cases e3 : y = d
          · subst e3; omega
          rw [v y e1 e2 e3 e4] at hzy ⊢
          rw [v1]; omega
        by_cases f2 : z = x + 1
        · subst f2
          by_cases e3 : y = d
          · subst e3; omega
          rw [v y e1 e2 e3 e4] at hzy ⊢
          rw [v2]; omega
        by_cases e3 : y = d
        · subst e3
          rw [v3] at hzy ⊢
          rw [v z f1 f2 (by omega) (by omega)]
          have := h.inv z hz
          have := hout z hz f1 f2 (by omega) (by omega)
          by_contra hn
          have a12 := h.nested (x + 1) hb (M z) (h.mem z hz)
          rw [h.inv z hz, ← hddef] at a12
          omega
        rw [v y e1 e2 e3 e4] at hzy ⊢
        by_cases f3 : z = d
        · subst f3; rw [v3]; omega
        by_cases f4 : z = c
        · subst f4; rw [v4]; omega
        rw [v z f1 f2 f3 f4]
        exact a7 hyz hzy
    -- the four changed points apart
    set S : Finset ℕ := {x, x + 1, d, c}
    have hS : S ⊆ Finset.range (2 * n) := by
      intro y hy
      have := h.mem _ hb
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [Finset.mem_range]
      omega
    have hsplit : ∀ g g' : ℕ → ℕ, (∀ y ∈ Finset.range (2 * n) \ S, g y = g' y) →
        ∃ r, ∑ y ∈ Finset.range (2 * n), g y = r + (g x + g (x + 1) + g d + g c) ∧
          ∑ y ∈ Finset.range (2 * n), g' y = r + (g' x + g' (x + 1) + g' d + g' c) := by
      intro g g' hgg
      have e : ∀ k : ℕ → ℕ, ∑ y ∈ S, k y = k x + k (x + 1) + k d + k c := fun k => by
        rw [show S = {x, x + 1, d, c} from rfl,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton]
        omega
      refine ⟨∑ y ∈ Finset.range (2 * n) \ S, g y, ?_, ?_⟩
      · rw [← Finset.sum_sdiff hS, e]
      · rw [← Finset.sum_sdiff hS, e, Finset.sum_congr rfl hgg]
    have hsame : ∀ y ∈ Finset.range (2 * n) \ S, M' y = M y := fun y hy => by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact v y hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2
    obtain ⟨r, r1, r2⟩ := hsplit (fun y => M y - y) (fun y => M' y - y)
      fun y hy => by rw [hsame y hy]
    obtain ⟨q, q1, q2⟩ := hsplit (fun y => if y < M y then y else 0)
      (fun y => if y < M' y then y else 0) fun y hy => by rw [hsame y hy]
    simp only [v1, v2, v3, v4, ← hcdef, ← hddef, hMc, hMd] at r1 r2 q1 q2
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)] at q1
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)] at q2
    -- the two letters exchanged
    have hxp := h.parity hx
    have hbp := h.parity hb
    rw [← hcdef] at hxp
    rw [← hddef] at hbp
    obtain ⟨i, j, hij, hrest, hπi, hπj⟩ : ∃ i j : Fin n, i ≠ j ∧
        (∀ k : Fin n, k ≠ i → k ≠ j →
          2 * (k : ℕ) ≠ x ∧ 2 * (k : ℕ) ≠ x + 1 ∧ 2 * (k : ℕ) ≠ d ∧ 2 * (k : ℕ) ≠ c) ∧
        (M' (2 * i) / 2 = M (2 * j) / 2) ∧ (M' (2 * j) / 2 = M (2 * i) / 2) := by
      have hd : d < 2 * n := h.mem _ hb
      rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2
      · refine ⟨⟨x / 2, by omega⟩, ⟨d / 2, by omega⟩, ?_, fun k h1 h2 => ?_, ?_, ?_⟩
        · simp [Fin.ext_iff]; omega
        · simp [Fin.ext_iff] at h1 h2; omega
        · simp [show 2 * (x / 2) = x by omega, show 2 * (d / 2) = d by omega, v1, hMd]
        · simp [show 2 * (x / 2) = x by omega, show 2 * (d / 2) = d by omega, v3, ← hcdef]
      · refine ⟨⟨c / 2, by omega⟩, ⟨(x + 1) / 2, by omega⟩, ?_, fun k h1 h2 => ?_, ?_, ?_⟩
        · simp [Fin.ext_iff]; omega
        · simp [Fin.ext_iff] at h1 h2; omega
        · simp [show 2 * (c / 2) = c by omega, show 2 * ((x + 1) / 2) = x + 1 by omega, v4,
            ← hddef]
        · simp [show 2 * (c / 2) = c by omega, show 2 * ((x + 1) / 2) = x + 1 by omega, v2, hMc]
    have hπ' : ∀ k : Fin n, ((π * Equiv.swap i j) k : ℕ) = M' (2 * k) / 2 := by
      intro k
      rw [Equiv.Perm.mul_apply]
      by_cases e1 : k = i
      · rw [e1, Equiv.swap_apply_left, hπ, hπi]
      by_cases e2 : k = j
      · rw [e2, Equiv.swap_apply_right, hπ, hπj]
      obtain ⟨a1, a2, a3, a4⟩ := hrest k e1 e2
      rw [Equiv.swap_apply_of_ne_of_ne e1 e2, hπ, v _ a1 a2 a3 a4]
    have key := ih _ (by omega) h' (π * Equiv.swap i j) hπ' rfl
    rw [map_mul, Equiv.Perm.sign_swap hij] at key
    have hpar : startSum n M % 2 = (startSum n M' + 1) % 2 := by
      simp only [startSum]; omega
    have hs : Equiv.Perm.sign π = (-1) ^ (startSum n M' + 1) := by
      rw [pow_succ, ← key, mul_assoc]
      simp
    rw [hs]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff, hpar])
  · push Not at hfar
    have hone : ∀ i < n, M (2 * i) = 2 * i + 1 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ihi =>
        intro hi
        have hm := h.mem (2 * i) (by omega)
        have hne := h.ne (2 * i) (by omega)
        have hf := hfar (2 * i) (by omega)
        have hf' := hfar (M (2 * i)) hm
        have hi' := h.inv (2 * i) (by omega)
        rw [hi'] at hf'
        by_contra hne'
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have e := ihi j (by omega) (by omega)
        have e' := h.inv (2 * j) (by omega)
        rw [e] at e'
        rw [show M (2 * (j + 1)) = 2 * j + 1 by omega, e'] at hi'
        omega
    have h1 : π = 1 := Equiv.ext fun i => Fin.ext (by
      rw [hπ, hone i i.2, Equiv.Perm.one_apply]; omega)
    have hval : startSum n M % 2 = 0 := by
      rw [startSum, Finset.sum_nat_mod, Finset.sum_eq_zero, Nat.zero_mod]
      intro y hy
      rw [Finset.mem_range] at hy
      rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2
      · split_ifs <;> omega
      · obtain ⟨i, rfl⟩ : ∃ i, y = 2 * i + 1 := ⟨y / 2, by omega⟩
        have e := hone i (by omega)
        have := h.inv (2 * i) (by omega)
        rw [e] at this
        rw [this, if_neg (by omega), Nat.zero_mod]
    rw [h1, map_one, (Nat.even_iff.2 hval).neg_one_pow]

end Canon.NoncrossingMatching
