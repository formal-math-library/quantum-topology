/-
Counting cycles of a permutation changed by transpositions.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Cycles of a permutation times transpositions

The number of cycles of a permutation of a finite set changes by one when it is multiplied by a
transposition.  This gives the bound on the number of cycles of a product of `k` transpositions
with `σ` in terms of `k` and the common orbits, which bounds genera of ribbon surfaces.

## Main results

* `cycleCount_swap_mul_of_sameCycle`, `cycleCount_swap_mul_of_not_sameCycle`: the two cases.
* `cycleCount_swapProd_add_le`: `c(tσ) + c(σ) ≤ k + 2o`, with `o` the number of common orbits.
* `cycleCount_splice`: splicing the cycles of a rotation system into a successor map.
-/

open Equiv Equiv.Perm

namespace StableMappingClass

variable {α : Type*}

/-- An equivalence relation with the classes of two given elements merged. -/
def joinPair (s : Setoid α) (a b : α) : Setoid α where
  r x y := s.r x y ∨ (s.r x a ∧ s.r y b) ∨ (s.r x b ∧ s.r y a)
  iseqv :=
    { refl := fun x => Or.inl (s.refl' x)
      symm := by
        rintro x y (h | ⟨h, h'⟩ | ⟨h, h'⟩)
        · exact Or.inl (s.symm' h)
        · exact Or.inr (Or.inr ⟨h', h⟩)
        · exact Or.inr (Or.inl ⟨h', h⟩)
      trans := by
        rintro x y z (h | ⟨h, h'⟩ | ⟨h, h'⟩) (k | ⟨k, k'⟩ | ⟨k, k'⟩)
        all_goals first
          | exact Or.inl (s.trans' h k)
          | exact Or.inl (s.trans' h (s.symm' k'))
          | exact Or.inr (Or.inl ⟨s.trans' h k, k'⟩)
          | exact Or.inr (Or.inr ⟨s.trans' h k, k'⟩)
          | exact Or.inr (Or.inl ⟨h, s.trans' (s.symm' k) h'⟩)
          | exact Or.inr (Or.inr ⟨h, s.trans' (s.symm' k) h'⟩)
          | exact Or.inr (Or.inl ⟨h, k'⟩)
          | exact Or.inr (Or.inr ⟨h, k'⟩) }

/-- Merging makes an equivalence relation coarser. -/
theorem le_joinPair (s : Setoid α) (a b : α) : s ≤ joinPair s a b := fun _ _ h => Or.inl h

/-- The merged relation relates the two given elements. -/
theorem joinPair_rel (s : Setoid α) (a b : α) : (joinPair s a b).r a b :=
  Or.inr (Or.inl ⟨s.refl' a, s.refl' b⟩)

/-- Merging is the least coarser relation relating the two elements. -/
theorem joinPair_le {s t : Setoid α} {a b : α} (h : s ≤ t) (hab : t.r a b) :
    joinPair s a b ≤ t := by
  rintro x y (hxy | ⟨hx, hy⟩ | ⟨hx, hy⟩)
  · exact h hxy
  · exact t.trans' (h hx) (t.trans' hab (t.symm' (h hy)))
  · exact t.trans' (h hx) (t.trans' (t.symm' hab) (t.symm' (h hy)))

/-- Merging two elements that are already related changes nothing. -/
theorem joinPair_eq_self {s : Setoid α} {a b : α} (h : s.r a b) : joinPair s a b = s :=
  le_antisymm (joinPair_le le_rfl h) (le_joinPair s a b)

/-- Merging two different classes lowers the number of classes by one. -/
theorem card_quotient_joinPair [Finite α] {s : Setoid α} {a b : α} (h : ¬ s.r a b) :
    Nat.card (Quotient (joinPair s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  have : Nat.card {q : Quotient s // q ≠ Quotient.mk s b} =
      Nat.card (Quotient (joinPair s a b)) := by
    refine Nat.card_eq_of_bijective
      (fun q => Quotient.map' id (fun x y hxy => Or.inl hxy) q.1) ⟨?_, ?_⟩
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      induction p using Quotient.inductionOn with
      | h x =>
        induction q using Quotient.inductionOn with
        | h y =>
          rcases Quotient.exact hpq with e | ⟨_, e⟩ | ⟨e, _⟩
          · exact Subtype.ext (Quotient.sound e)
          · exact absurd (Quotient.sound e) hq
          · exact absurd (Quotient.sound e) hp
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        by_cases hx : s.r x b
        · exact ⟨⟨Quotient.mk s a, fun e => h (Quotient.exact e)⟩,
            Quotient.sound (Or.inr (Or.inl ⟨s.refl' a, hx⟩))⟩
        · exact ⟨⟨Quotient.mk s x, fun e => hx (Quotient.exact e)⟩, rfl⟩
  rw [← this]
  have := Fintype.ofFinite (Quotient s)
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.2 ⟨Quotient.mk s b⟩
  omega

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def cycleCount (σ : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid σ))

section Swap

variable [DecidableEq α]

/-- Multiplication by a transposition keeps every class of the merged cycle relation. -/
theorem sameCycle_le_joinPair_swap_mul [Finite α] (σ : Perm α) (a b : α) :
    SameCycle.setoid σ ≤ joinPair (SameCycle.setoid (swap a b * σ)) a b := by
  intro x y hxy
  obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hxy
  clear hxy
  induction n with
  | zero => exact (joinPair _ a b).refl' x
  | succ n ih =>
    refine (joinPair _ a b).trans' ih ?_
    rw [pow_succ', Perm.mul_apply]
    generalize (σ ^ n) x = z
    have hz : SameCycle (swap a b * σ) z ((swap a b * σ) z) :=
      sameCycle_apply_right.2 (SameCycle.refl _ _)
    rw [Perm.mul_apply] at hz
    by_cases ha : σ z = a
    · rw [ha, swap_apply_left] at hz
      exact Or.inr (Or.inr ⟨hz, ha ▸ SameCycle.refl _ _⟩)
    · by_cases hb : σ z = b
      · rw [hb, swap_apply_right] at hz
        exact Or.inr (Or.inl ⟨hz, hb ▸ SameCycle.refl _ _⟩)
      · rw [swap_apply_of_ne_of_ne ha hb] at hz
        exact Or.inl hz

/-- A transposition of two elements in different cycles puts them into one cycle. -/
theorem sameCycle_swap_mul [Finite α] {σ : Perm α} {a b : α} (h : ¬ SameCycle σ a b) :
    SameCycle (swap a b * σ) a b := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (σ ^ (m + 1)) a = a :=
    ⟨orderOf σ - 1, by
      rw [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one, Perm.one_apply]⟩
  classical
  have ex : ∃ k : ℕ, (σ ^ (k + 1)) a = a := ⟨m, hm⟩
  let n := Nat.find ex
  have hn : (σ ^ (n + 1)) a = a := Nat.find_spec ex
  have hlt : ∀ k < n, (σ ^ (k + 1)) a ≠ a := fun k hk => Nat.find_min ex hk
  have key : ∀ k ≤ n, ((swap a b * σ) ^ k) a = (σ ^ k) a := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply, ← Perm.mul_apply σ,
        ← pow_succ']
      exact swap_apply_of_ne_of_ne (hlt k (by omega))
        (fun e => h ⟨(k + 1 : ℕ), by rw [zpow_natCast]; exact e⟩)
  refine ⟨(n + 1 : ℕ), ?_⟩
  rw [zpow_natCast, pow_succ', Perm.mul_apply, key n le_rfl, Perm.mul_apply,
    ← Perm.mul_apply σ, ← pow_succ', hn, swap_apply_left]

/-- A transposition of two elements in one cycle separates them. -/
theorem not_sameCycle_swap_mul [Finite α] {σ : Perm α} {a b : α} (hab : a ≠ b)
    (h : SameCycle σ a b) : ¬ SameCycle (swap a b * σ) a b := by
  classical
  obtain ⟨i, hi⟩ := SameCycle.exists_nat_pow_eq h
  have ex : ∃ k : ℕ, (σ ^ k) a = b := ⟨i, hi⟩
  let n := Nat.find ex
  have hn : (σ ^ n) a = b := Nat.find_spec ex
  have hlt : ∀ k < n, (σ ^ k) a ≠ b := fun k hk => Nat.find_min ex hk
  have hret : ∀ k < n, 0 < k → (σ ^ k) a ≠ a := by
    intro k hk hk0 e
    refine hlt (n - k) (by omega) ?_
    calc (σ ^ (n - k)) a = (σ ^ (n - k) * σ ^ k) a := by rw [Perm.mul_apply, e]
      _ = b := by rw [← pow_add, Nat.sub_add_cancel hk.le, hn]
  intro hS
  obtain ⟨j, hj⟩ := SameCycle.exists_nat_pow_eq hS
  have key : ∀ j : ℕ, ∃ k < n, ((swap a b * σ) ^ j) a = (σ ^ k) a := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.pos_of_ne_zero fun e => hab (by rw [e] at hn; exact hn), rfl⟩
    | succ j ih =>
      obtain ⟨k, hk, e⟩ := ih
      rw [pow_succ', Perm.mul_apply, e, Perm.mul_apply, ← Perm.mul_apply σ, ← pow_succ']
      by_cases hk' : k + 1 = n
      · refine ⟨0, by omega, ?_⟩
        rw [hk', hn, swap_apply_right]
        rfl
      · exact ⟨k + 1, by omega, swap_apply_of_ne_of_ne (hret _ (by omega) (by omega))
          (hlt _ (by omega))⟩
  obtain ⟨k, hk, e⟩ := key j
  exact hlt k hk (e ▸ hj)

/-- A transposition of two elements in different cycles lowers the number of cycles by one. -/
theorem cycleCount_swap_mul_of_not_sameCycle [Finite α] {σ : Perm α} {a b : α}
    (h : ¬ SameCycle σ a b) : cycleCount (swap a b * σ) + 1 = cycleCount σ := by
  have e : SameCycle.setoid (swap a b * σ) = joinPair (SameCycle.setoid σ) a b := by
    refine le_antisymm ?_ (joinPair_le ?_ (sameCycle_swap_mul h))
    · simpa [← mul_assoc] using sameCycle_le_joinPair_swap_mul (swap a b * σ) a b
    · exact (sameCycle_le_joinPair_swap_mul σ a b).trans
        (joinPair_eq_self (sameCycle_swap_mul h)).le
  rw [cycleCount, cycleCount, e]
  exact card_quotient_joinPair h

/-- A transposition of two different elements of one cycle raises the number of cycles by one. -/
theorem cycleCount_swap_mul_of_sameCycle [Finite α] {σ : Perm α} {a b : α} (hab : a ≠ b)
    (h : SameCycle σ a b) : cycleCount (swap a b * σ) = cycleCount σ + 1 := by
  have := cycleCount_swap_mul_of_not_sameCycle (not_sameCycle_swap_mul hab h)
  rwa [← mul_assoc, swap_mul_self, one_mul, eq_comm] at this

/-- A product of transpositions given by a list of pairs. -/
def swapProd (l : List (α × α)) : Perm α :=
  (l.map fun p => swap p.1 p.2).prod

/-- The product of a list with a pair in front. -/
@[simp]
theorem swapProd_cons (p : α × α) (l : List (α × α)) :
    swapProd (p :: l) = swap p.1 p.2 * swapProd l := List.prod_cons

/-- Each transposition changes the parity of the number of cycles. -/
theorem cycleCount_swapProd_parity [Finite α] (σ : Perm α) (l : List (α × α))
    (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    Even (cycleCount (swapProd l * σ) + cycleCount σ + l.length) := by
  induction l with
  | nil => simp [swapProd]
  | cons p l ih =>
    obtain ⟨m, hm⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [swapProd_cons, mul_assoc, List.length_cons]
    by_cases h : SameCycle (swapProd l * σ) p.1 p.2
    · rw [cycleCount_swap_mul_of_sameCycle (hl p List.mem_cons_self) h]
      exact ⟨m + 1, by omega⟩
    · have := cycleCount_swap_mul_of_not_sameCycle h
      exact ⟨m, by omega⟩

/-- A product of `k` transpositions with a permutation has at most `k` cycles more than it. -/
theorem cycleCount_swapProd_le [Finite α] (σ : Perm α) (l : List (α × α)) :
    cycleCount (swapProd l * σ) ≤ cycleCount σ + l.length := by
  induction l with
  | nil => simp [swapProd]
  | cons p l ih =>
    rw [swapProd_cons, mul_assoc, List.length_cons]
    by_cases hp : p.1 = p.2
    · rw [hp, swap_self, ← Perm.one_def, one_mul]
      omega
    by_cases h : SameCycle (swapProd l * σ) p.1 p.2
    · rw [cycleCount_swap_mul_of_sameCycle hp h]
      omega
    · have := cycleCount_swap_mul_of_not_sameCycle h
      omega

/-- The relation generated by the cycles of a permutation and a list of pairs. -/
def joinList (σ : Perm α) : List (α × α) → Setoid α
  | [] => SameCycle.setoid σ
  | p :: l => joinPair (joinList σ l) p.1 p.2

/-- The cycles of the product lie in the common orbits. -/
theorem sameCycle_swapProd_le [Finite α] (σ : Perm α) (l : List (α × α)) :
    SameCycle.setoid (swapProd l * σ) ≤ joinList σ l := by
  induction l with
  | nil => simp [swapProd, joinList]
  | cons p l ih =>
    rw [swapProd_cons, mul_assoc]
    refine le_trans ?_ (joinPair_le (ih.trans (le_joinPair _ _ _)) (joinPair_rel _ _ _))
    simpa [← mul_assoc] using
      sameCycle_le_joinPair_swap_mul (swap p.1 p.2 * (swapProd l * σ)) p.1 p.2

/-- **The genus inequality.**  If `k` transpositions and `σ` have `o` common orbits, then the
product has at most `k + 2o - c(σ)` cycles. -/
theorem cycleCount_swapProd_add_le [Finite α] (σ : Perm α) (l : List (α × α)) :
    cycleCount (swapProd l * σ) + cycleCount σ ≤
      l.length + 2 * Nat.card (Quotient (joinList σ l)) := by
  induction l with
  | nil => simp [swapProd, joinList, cycleCount, two_mul]
  | cons p l ih =>
    rw [swapProd_cons, mul_assoc, List.length_cons, joinList]
    by_cases h : (joinList σ l).r p.1 p.2
    · rw [joinPair_eq_self h]
      have := cycleCount_swapProd_le (swapProd l * σ) [p]
      simp only [swapProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.length_cons, List.length_nil] at this
      have e : swapProd l = (l.map fun p => swap p.1 p.2).prod := rfl
      rw [← e] at this
      omega
    · have h₁ := card_quotient_joinPair h
      have h₂ := cycleCount_swap_mul_of_not_sameCycle
        (fun e => h (sameCycle_swapProd_le σ l e))
      omega

end Swap

/-- **Splicing.**  Let `ν` have for cycles the fibres of `v`, each marked by `i`, and let `e` move
only the marks, as `s` moves the base.  Then `eν` has as many cycles as `s`. -/
theorem cycleCount_splice {β P : Type*} [Finite β] (ν e : Perm β) (s : Perm P) (v : β → P)
    (i : P → β) (hvi : ∀ p, v (i p) = p) (hν : ∀ x, v (ν x) = v x)
    (hconn : ∀ x, SameCycle ν x (i (v x))) (he : ∀ p, e (i p) = i (s p))
    (he' : ∀ x, (∀ p, i p ≠ x) → e x = x) : cycleCount (e * ν) = cycleCount s := by
  classical
  have step : ∀ x, SameCycle (e * ν) x (i (s (v x))) := by
    intro x
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (ν ^ (k + 1)) x = i (v x) := by
      obtain ⟨j, hj⟩ := SameCycle.exists_nat_pow_eq (hconn x)
      refine ⟨j + (orderOf ν - 1), ?_⟩
      rw [add_assoc, Nat.sub_add_cancel (orderOf_pos ν), pow_add, pow_orderOf_eq_one, mul_one]
      exact hj
    have ex : ∃ k : ℕ, (ν ^ (k + 1)) x = i (v x) := ⟨k, hk⟩
    let n := Nat.find ex
    have hn : (ν ^ (n + 1)) x = i (v x) := Nat.find_spec ex
    have hlt : ∀ k < n, (ν ^ (k + 1)) x ≠ i (v x) := fun k hk => Nat.find_min ex hk
    have hv : ∀ k : ℕ, v ((ν ^ k) x) = v x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, hν, ih]
    have key : ∀ k ≤ n, ((e * ν) ^ k) x = (ν ^ k) x := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih (by omega), Perm.mul_apply, ← Perm.mul_apply ν,
          ← pow_succ']
        refine he' _ fun p hp => hlt k (by omega) ?_
        rw [← hp]
        have := congrArg v hp
        rw [hvi, hv] at this
        rw [this]
    refine ⟨(n + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_succ', Perm.mul_apply, key n le_rfl, Perm.mul_apply,
      ← Perm.mul_apply ν, ← pow_succ', hn, he]
  have base : ∀ p q, SameCycle s p q → SameCycle (e * ν) (i p) (i q) := by
    intro p q hpq
    have : Finite P := Finite.of_surjective v fun p => ⟨i p, hvi p⟩
    obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hpq
    clear hpq
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ', Perm.mul_apply]
      simpa [hvi] using step (i ((s ^ n) p))
  have down : ∀ x, SameCycle s (v x) (v ((e * ν) x)) := by
    intro x
    rw [Perm.mul_apply]
    by_cases h : ∃ p, i p = ν x
    · obtain ⟨p, hp⟩ := h
      rw [← hp, he, hvi, ← hν x, ← hp, hvi]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · rw [he' _ (by simpa using h), hν]
  refine Nat.card_congr
    { toFun := Quotient.map' v ?_
      invFun := Quotient.map' i base
      left_inv := ?_
      right_inv := ?_ }
  · intro x y hxy
    obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hxy
    clear hxy
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (down _)
  · rintro ⟨x⟩
    refine Quotient.sound ?_
    have h₁ := step (i (v x))
    rw [hvi] at h₁
    exact h₁.trans (step x).symm
  · rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (hvi p)

end StableMappingClass
