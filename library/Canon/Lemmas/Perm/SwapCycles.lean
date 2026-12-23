import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycles of a permutation times a transposition

Cycles of a permutation multiplied by a transposition.

For a permutation `f` of a finite type and two points `p ≠ q`, the cycles of `f * swap p q`
are those of `f`, except that the cycles through `p` and `q` are merged (if they were different)
or the common cycle through `p` and `q` is cut in two (if they were the same).
-/

namespace Equiv.Perm

variable {α : Type*}

/-- An equivalence relation that relates every point to its image under `f` contains the
relation of lying in the same cycle of `f`. -/
theorem SameCycle.rel_of_forall_rel_apply {f : Perm α} {r : α → α → Prop} (hr : Equivalence r)
    (h : ∀ a, r a (f a)) {a b : α} (hab : f.SameCycle a b) : r a b := by
  obtain ⟨i, rfl⟩ := hab
  induction i with
  | zero => simpa using hr.refl a
  | succ i ih =>
    have h1 : (f ^ ((i : ℤ) + 1)) a = f ((f ^ (i : ℤ)) a) := by
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    rw [h1]
    exact hr.trans ih (h _)
  | pred i ih =>
    have h1 : (f ^ (-(i : ℤ) - 1)) a = f⁻¹ ((f ^ (-(i : ℤ))) a) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
    rw [h1]
    refine hr.trans ih (hr.symm ?_)
    simpa using h (f⁻¹ ((f ^ (-(i : ℤ))) a))

variable [DecidableEq α]

/-- `f * swap p q` sends `p` to `f q`. -/
theorem mul_swap_apply_left (f : Perm α) (p q : α) : (f * swap p q) p = f q := by
  simp

/-- `f * swap p q` sends `q` to `f p`. -/
theorem mul_swap_apply_right (f : Perm α) (p q : α) : (f * swap p q) q = f p := by
  simp

/-- `f * swap p q` agrees with `f` away from `p` and `q`. -/
theorem mul_swap_apply_of_ne_of_ne (f : Perm α) {p q a : α} (hp : a ≠ p) (hq : a ≠ q) :
    (f * swap p q) a = f a := by
  simp [swap_apply_of_ne_of_ne hp hq]

/-- If `p` and `q` lie on one cycle of `f * swap p q`, then every cycle of `f` lies inside a
cycle of `f * swap p q`. -/
theorem SameCycle.mul_swap_of_sameCycle_mul_swap {f : Perm α} {p q : α}
    (hpq : (f * swap p q).SameCycle p q) {a b : α} (hab : f.SameCycle a b) :
    (f * swap p q).SameCycle a b := by
  refine SameCycle.rel_of_forall_rel_apply (SameCycle.equivalence _) (fun a => ?_) hab
  by_cases hap : a = p
  · subst hap
    rw [← mul_swap_apply_right f a q]
    exact sameCycle_apply_right.2 hpq
  · by_cases haq : a = q
    · subst haq
      rw [← mul_swap_apply_left f p a]
      exact sameCycle_apply_right.2 hpq.symm
    · rw [← mul_swap_apply_of_ne_of_ne f hap haq]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)

/-- If `p` and `q` lie on different cycles of `f`, they lie on one cycle of `f * swap p q`:
the two cycles are merged. -/
theorem sameCycle_mul_swap_self_of_not_sameCycle [Finite α] {f : Perm α} {p q : α}
    (h : ¬ f.SameCycle p q) : (f * swap p q).SameCycle p q := by
  have key : ∀ j : ℕ, 1 ≤ j → (∀ i : ℕ, 1 ≤ i → i < j → (f ^ i) p ≠ p) →
      (f * swap p q).SameCycle q ((f ^ j) p) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [pow_one, ← mul_swap_apply_right f p q]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    | succ j hj ih =>
      intro hmin
      have h1 : (f ^ j) p ≠ p := hmin j hj (Nat.lt_succ_self j)
      have h2 : (f ^ j) p ≠ q := fun h2 => h ⟨j, by simpa using h2⟩
      have h3 : (f ^ (j + 1)) p = (f * swap p q) ((f ^ j) p) := by
        rw [mul_swap_apply_of_ne_of_ne f h1 h2, pow_succ', Perm.mul_apply]
      rw [h3]
      exact sameCycle_apply_right.2 (ih fun i hi hij => hmin i hi (Nat.lt_succ_of_lt hij))
  have hex : ∃ j : ℕ, 1 ≤ j ∧ (f ^ j) p = p :=
    ⟨orderOf f, orderOf_pos f, by simp [pow_orderOf_eq_one]⟩
  classical
  have hfind := Nat.find_spec hex
  have hmin : ∀ i : ℕ, 1 ≤ i → i < Nat.find hex → (f ^ i) p ≠ p := fun i hi hlt hip =>
    Nat.find_min hex hlt ⟨hi, hip⟩
  have := key (Nat.find hex) hfind.1 hmin
  rw [hfind.2] at this
  exact this.symm

/-- **Merging.** If `p` and `q` lie on different cycles of `f`, then two points lie on one cycle
of `f * swap p q` exactly when they lie on one cycle of `f`, or one lies on the cycle of `p` and
the other on the cycle of `q`. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle [Finite α] {f : Perm α} {p q : α}
    (h : ¬ f.SameCycle p q) (a b : α) :
    (f * swap p q).SameCycle a b ↔
      f.SameCycle a b ∨ (f.SameCycle a p ∧ f.SameCycle q b) ∨
        (f.SameCycle a q ∧ f.SameCycle p b) := by
  have hpq := sameCycle_mul_swap_self_of_not_sameCycle h
  constructor
  · intro hab
    refine SameCycle.rel_of_forall_rel_apply
      (r := fun a b => f.SameCycle a b ∨ (f.SameCycle a p ∧ f.SameCycle q b) ∨
        (f.SameCycle a q ∧ f.SameCycle p b)) ⟨?_, ?_, ?_⟩ (fun a => ?_) hab
    · exact fun a => Or.inl (SameCycle.refl _ _)
    · rintro a b (hab | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl hab.symm
      · exact Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)
      · exact Or.inr (Or.inl ⟨h2.symm, h1.symm⟩)
    · rintro a b c (hab | ⟨h1, h2⟩ | ⟨h1, h2⟩) (hbc | ⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (Or.inl ⟨hab.trans h3, h4⟩)
      · exact Or.inr (Or.inr ⟨hab.trans h3, h4⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.trans hbc⟩)
      · exact absurd (h2.trans h3).symm h
      · exact Or.inl (h1.trans h4)
      · exact Or.inr (Or.inr ⟨h1, h2.trans hbc⟩)
      · exact Or.inl (h1.trans h4)
      · exact absurd (h2.trans h3) h
    · by_cases hap : a = p
      · subst hap
        rw [mul_swap_apply_left]
        exact Or.inr (Or.inl ⟨SameCycle.refl _ _, sameCycle_apply_right.2 (SameCycle.refl _ _)⟩)
      · by_cases haq : a = q
        · subst haq
          rw [mul_swap_apply_right]
          exact Or.inr (Or.inr ⟨SameCycle.refl _ _, sameCycle_apply_right.2 (SameCycle.refl _ _)⟩)
        · rw [mul_swap_apply_of_ne_of_ne f hap haq]
          exact Or.inl (sameCycle_apply_right.2 (SameCycle.refl _ _))
  · have mono : ∀ {a b : α}, f.SameCycle a b → (f * swap p q).SameCycle a b :=
      fun hab => SameCycle.mul_swap_of_sameCycle_mul_swap hpq hab
    rintro (hab | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono hab
    · exact (mono h1).trans (hpq.trans (mono h2))
    · exact (mono h1).trans (hpq.symm.trans (mono h2))

/-- **Cutting.** If `p ≠ q` lie on one cycle of `f`, they lie on different cycles of
`f * swap p q`. -/
theorem not_sameCycle_mul_swap_self_of_sameCycle [Finite α] {f : Perm α} {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) : ¬ (f * swap p q).SameCycle p q := by
  classical
  have hex : ∃ k : ℕ, (f ^ k) p = q := by
    obtain ⟨i, _, hi⟩ := h.exists_pow_eq'
    exact ⟨i, hi⟩
  have hk := Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < Nat.find hex → (f ^ j) p ≠ q := fun j hj => Nat.find_min hex hj
  have hk1 : 1 ≤ Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hk
      exact absurd (by simpa using hk) hpq
    · exact h0
  -- no `f ^ j p` with `1 ≤ j ≤ k` is `p`
  have hne : ∀ j : ℕ, 1 ≤ j → j ≤ Nat.find hex → (f ^ j) p ≠ p := by
    intro j hj1 hjk hjp
    rcases Nat.lt_or_ge j (Nat.find hex) with hlt | hge
    · refine hmin (Nat.find hex - j) (by omega) ?_
      have h1 : (f ^ (Nat.find hex - j)) ((f ^ j) p) = q := by
        rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjk, hk]
      rwa [hjp] at h1
    · have : j = Nat.find hex := le_antisymm hjk hge
      rw [this, hk] at hjp
      exact hpq hjp.symm
  -- the set of `f ^ j p`, `1 ≤ j ≤ k`, is stable under `f * swap p q`
  have hstab : ∀ i : ℕ, ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.find hex ∧
      ((f * swap p q) ^ i) q = (f ^ j) p := by
    intro i
    induction i with
    | zero => exact ⟨Nat.find hex, hk1, le_rfl, by simpa using hk.symm⟩
    | succ i ih =>
      obtain ⟨j, hj1, hjk, hj⟩ := ih
      rw [pow_succ', Perm.mul_apply, hj]
      rcases Nat.lt_or_ge j (Nat.find hex) with hlt | hge
      · refine ⟨j + 1, by omega, hlt, ?_⟩
        rw [mul_swap_apply_of_ne_of_ne f (hne j hj1 hjk) (hmin j hlt), pow_succ', Perm.mul_apply]
      · have hjk' : j = Nat.find hex := le_antisymm hjk hge
        refine ⟨1, le_rfl, hk1, ?_⟩
        rw [hjk', hk, mul_swap_apply_right, pow_one]
  intro hsame
  obtain ⟨i, _, hi⟩ := hsame.symm.exists_pow_eq'
  obtain ⟨j, hj1, hjk, hj⟩ := hstab i
  exact hne j hj1 hjk (hj.symm.trans hi)

/-- For `p ≠ q`, the points `p` and `q` lie on one cycle of `f * swap p q` exactly when they lie
on different cycles of `f`. -/
theorem sameCycle_mul_swap_self_iff [Finite α] {f : Perm α} {p q : α} (hpq : p ≠ q) :
    (f * swap p q).SameCycle p q ↔ ¬ f.SameCycle p q :=
  ⟨fun h h' => not_sameCycle_mul_swap_self_of_sameCycle hpq h' h,
    sameCycle_mul_swap_self_of_not_sameCycle⟩

/-- `f * swap p q * swap p q = f`. -/
theorem mul_swap_mul_swap (f : Perm α) (p q : α) : f * swap p q * swap p q = f := by
  rw [mul_assoc, swap_mul_self, mul_one]

/-- **Cutting, the relation.** If `p ≠ q` lie on one cycle of `f`, then two points lie on one
cycle of `f` exactly when they lie on one cycle of `f * swap p q`, or one lies on the new cycle
of `p` and the other on the new cycle of `q`. -/
theorem sameCycle_iff_mul_swap_of_sameCycle [Finite α] {f : Perm α} {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) (a b : α) :
    f.SameCycle a b ↔
      (f * swap p q).SameCycle a b ∨
        ((f * swap p q).SameCycle a p ∧ (f * swap p q).SameCycle q b) ∨
        ((f * swap p q).SameCycle a q ∧ (f * swap p q).SameCycle p b) := by
  have h' := not_sameCycle_mul_swap_self_of_sameCycle hpq h
  have := sameCycle_mul_swap_iff_of_not_sameCycle h' a b
  rwa [mul_swap_mul_swap] at this

/-- If `p ≠ q` lie on one cycle of `f`, every cycle of `f * swap p q` lies inside a cycle
of `f`. -/
theorem SameCycle.of_mul_swap_of_sameCycle [Finite α] {f : Perm α} {p q : α} (hpq : p ≠ q)
    (h : f.SameCycle p q) {a b : α} (hab : (f * swap p q).SameCycle a b) : f.SameCycle a b :=
  (sameCycle_iff_mul_swap_of_sameCycle hpq h a b).2 (Or.inl hab)

/-- If `p` and `q` lie on different cycles of `f`, every cycle of `f` lies inside a cycle of
`f * swap p q`. -/
theorem SameCycle.mul_swap_of_not_sameCycle [Finite α] {f : Perm α} {p q : α}
    (h : ¬ f.SameCycle p q) {a b : α} (hab : f.SameCycle a b) : (f * swap p q).SameCycle a b :=
  (sameCycle_mul_swap_iff_of_not_sameCycle h a b).2 (Or.inl hab)

/-- Two transpositions on four distinct points commute after any permutation. -/
theorem mul_swap_mul_swap_comm (f : Perm α) {p₁ q₁ p₂ q₂ : α} (hd : [p₁, q₁, p₂, q₂].Nodup) :
    f * swap p₁ q₁ * swap p₂ q₂ = f * swap p₂ q₂ * swap p₁ q₁ := by
  have h : Commute (swap p₁ q₁) (swap p₂ q₂) := by
    refine Disjoint.commute ?_
    intro x
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hd
    by_cases h1 : x = p₁
    · subst h1
      right
      exact swap_apply_of_ne_of_ne hd.1.2.1 hd.1.2.2
    · by_cases h2 : x = q₁
      · subst h2
        right
        exact swap_apply_of_ne_of_ne hd.2.1.1 hd.2.1.2
      · left
        exact swap_apply_of_ne_of_ne h1 h2
  rw [mul_assoc, h.eq, ← mul_assoc]

end Equiv.Perm
