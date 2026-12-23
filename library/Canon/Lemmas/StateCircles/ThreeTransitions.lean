import Canon.Lemmas.StateCircles.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# The three transitions at a crossing

Setting of `Canon.Lemmas.StateCircles.Basic`: darts `H`, an edge involution `α`, and a pairing `τ`
of the darts at every crossing; the closed curves are the classes of `circleSetoid α τ`.

At one crossing with darts `a b c d` there are exactly three pairings: `{a b | c d}`, `{a c | b d}`
and `{a d | b c}` (two smoothings and "both strands pass through"). This file proves, with no
planarity assumption, that if the pairings at all other crossings are kept fixed, then the three
numbers of closed curves are `m + 2, m + 1, m + 1` in some order, so that

`(-2) ^ N₁ + (-2) ^ N₂ + (-2) ^ N₃ = 0`.

The pairing giving `m + 2` curves is the one that agrees with the way the rest of the diagram
joins the four darts (`three_transitions_aux`); a two-colouring of the darts that the edge
involution and the other pairings reverse has different colours on the two darts of each such
pair.

The proof studies the diagram with the crossing removed: there the class of a dart `s` of the
crossing is its orbit under the permutation `τ₀ α`, which `α` and `τ₀` reverse
(`alpha_zpow_apply`, `tau_zpow_apply`), and it contains exactly one other dart of the crossing
(`exists_partner`).
-/

open Equiv

namespace StateCircles

variable {H : Type*}

theorem circleSetoid_left (α τ : H → H) (x : H) : circleSetoid α τ x (α x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem circleSetoid_right (α τ : H → H) (x : H) : circleSetoid α τ x (τ x) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- An equivalence relation that relates every dart to its images under `α` and `τ` contains
`circleSetoid α τ`. -/
theorem circleSetoid_le {α τ : H → H} {r : Setoid H} (h1 : ∀ x, r x (α x))
    (h2 : ∀ x, r x (τ x)) : circleSetoid α τ ≤ r :=
  Setoid.eqvGen_le fun x y h => by
    rcases h with rfl | rfl
    · exact h1 x
    · exact h2 x

section Structure

variable (α τ : Perm H)

/-- Every dart is on the same closed curve as its images under the powers of `τ α`. -/
theorem circleSetoid_zpow (x : H) (k : ℤ) : circleSetoid α τ x (((τ * α) ^ k) x) := by
  have hstep : ∀ y, circleSetoid α τ y ((τ * α) y) := fun y =>
    Setoid.trans' _ (circleSetoid_left α τ y) (circleSetoid_right α τ (α y))
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have : ((τ * α) ^ ((i : ℤ) + 1)) x = (τ * α) (((τ * α) ^ (i : ℤ)) x) := by
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    rw [this]
    exact Setoid.trans' _ ih (hstep _)
  | pred i ih =>
    have : (τ * α) (((τ * α) ^ (-(i : ℤ) - 1)) x) = ((τ * α) ^ (-(i : ℤ))) x := by
      rw [← Perm.mul_apply, ← zpow_one_add]; congr 2; exact add_sub_cancel _ _
    have h2 := hstep (((τ * α) ^ (-(i : ℤ) - 1)) x)
    rw [this] at h2
    exact Setoid.trans' _ ih (Setoid.symm' _ h2)

variable {α τ}

/-- Reflection formula: for involutions `α`, `τ` and a fixed point `s` of `τ`, the map `α`
reverses the orbit of `s` under `τ α`. -/
theorem alpha_zpow_apply (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) {s : H} (hs : τ s = s)
    (k : ℤ) : α (((τ * α) ^ k) s) = ((τ * α) ^ (-k - 1)) s := by
  have hα' : α⁻¹ = α := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hα x).symm
  have hτ' : τ⁻¹ = τ := by ext x; rw [Perm.inv_eq_iff_eq]; exact (hτ x).symm
  have hconj : α * (τ * α) * α⁻¹ = (τ * α)⁻¹ := by
    rw [mul_inv_rev, hα', hτ']; ext x; simp [hα]
  have h1 : α * (τ * α) ^ k * α⁻¹ = (τ * α) ^ (-k) := by
    rw [← conj_zpow, hconj, inv_zpow, zpow_neg]
  have h2 : α s = (τ * α)⁻¹ s := by
    rw [Perm.eq_inv_iff_eq, Perm.mul_apply, hα, hs]
  have h3 : α (((τ * α) ^ k) s) = (α * (τ * α) ^ k * α⁻¹) (α s) := by
    simp [Perm.mul_apply]
  rw [h3, h1, h2, ← Perm.mul_apply, ← zpow_neg_one, ← zpow_add]
  congr 2

/-- Reflection formula for `τ`: it sends the `k`-th point of the orbit of its fixed point `s`
under `τ α` to the `-k`-th. -/
theorem tau_zpow_apply (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) {s : H} (hs : τ s = s)
    (k : ℤ) : τ (((τ * α) ^ k) s) = ((τ * α) ^ (-k)) s := by
  have h : ∀ x, τ x = (τ * α) (α x) := fun x => by rw [Perm.mul_apply, hα]
  rw [h, alpha_zpow_apply hα hτ hs, ← Perm.mul_apply, ← zpow_one_add]
  congr 2; exact add_sub_cancel _ _

/-- For involutions `α`, `τ`, the class of a fixed point `s` of `τ` is its orbit under `τ α`. -/
theorem circleSetoid_iff_zpow (hα : ∀ x, α (α x) = x) (hτ : ∀ x, τ (τ x) = x) {s : H}
    (hs : τ s = s) (y : H) : circleSetoid α τ s y ↔ ∃ k : ℤ, y = ((τ * α) ^ k) s := by
  constructor
  · intro h
    let P : H → Prop := fun x => ∃ k : ℤ, x = ((τ * α) ^ k) s
    have hle : circleSetoid α τ ≤ Setoid.ker P := by
      apply circleSetoid_le
      · intro x
        change P x = P (α x)
        apply propext
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨_, alpha_zpow_apply hα hτ hs k⟩
        · rintro ⟨k, hk⟩
          refine ⟨-k - 1, ?_⟩
          rw [← alpha_zpow_apply hα hτ hs k, ← hk, hα]
      · intro x
        change P x = P (τ x)
        apply propext
        constructor
        · rintro ⟨k, rfl⟩; exact ⟨_, tau_zpow_apply hα hτ hs k⟩
        · rintro ⟨k, hk⟩
          refine ⟨-k, ?_⟩
          rw [← tau_zpow_apply hα hτ hs k, ← hk, hτ]
    have h' : P s = P y := hle h
    exact h'.mp ⟨0, by simp⟩
  · rintro ⟨k, rfl⟩
    exact circleSetoid_zpow α τ s k

end Structure

section Partner

variable {α τ : Perm H}

theorem zpow_apply_eq_iff (σ : Perm H) (s : H) (j : ℤ) :
    (σ ^ j) s = s ↔ (MulAction.period σ s : ℤ) ∣ j := by
  rw [← MulAction.zpow_smul_eq_iff_period_dvd]; rfl

theorem period_pos [Finite H] (σ : Perm H) (s : H) : 0 < MulAction.period σ s :=
  MulAction.period_pos_of_orderOf_pos (orderOf_pos σ) s

/-- If `α` is an involution without fixed points and `τ` an involution, then the orbit under
`τ α` of a fixed point of `τ` has even length: an odd orbit would contain a fixed point of `α`. -/
theorem even_period (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ : ∀ x, τ (τ x) = x)
    {s : H} (hs : τ s = s) : Even (MulAction.period (τ * α) s) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, hj⟩ := hodd
  apply hαf (((τ * α) ^ (j : ℤ)) s)
  rw [alpha_zpow_apply hα hτ hs]
  have h : ((τ * α) ^ (-(j : ℤ) - 1 - j)) s = s := by
    rw [zpow_apply_eq_iff, hj]
    exact ⟨-1, by push_cast; ring⟩
  calc ((τ * α) ^ (-(j : ℤ) - 1)) s = ((τ * α) ^ ((j : ℤ) + (-(j : ℤ) - 1 - j))) s := by
        congr 2; exact le_antisymm (sub_le_iff_le_add'.1 le_rfl) (le_sub_iff_add_le'.1 le_rfl)
    _ = ((τ * α) ^ (j : ℤ)) s := by rw [zpow_add, Perm.mul_apply, h]

/-- **Paths end at a second free dart.** Let `α` be an involution without fixed points and `τ` an
involution (its fixed points are the "free" darts). The class of a free dart `s` contains exactly
one other free dart `s'`; and every two-colouring of the darts that `α` reverses, and that `τ`
reverses away from its fixed points, takes different values at `s` and `s'`. -/
theorem exists_partner [Finite H] (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) {s : H} (hs : τ s = s) :
    ∃ s', s' ≠ s ∧ τ s' = s' ∧ circleSetoid α τ s s' ∧
      (∀ y, circleSetoid α τ s y → τ y = y → y = s ∨ y = s') ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, τ x ≠ x → ι (τ x) = !ι x) →
        ι s' = !ι s) := by
  set σ := τ * α with hσ
  obtain ⟨m, hm⟩ := even_period hα hαf hτ hs
  have hpos := period_pos σ s
  have hm0 : 0 < m := by rw [hm] at hpos; omega
  have hfix : ∀ k : ℤ, τ ((σ ^ k) s) = (σ ^ k) s ↔ ((m : ℤ) ∣ k) := by
    intro k
    rw [tau_zpow_apply hα hτ hs]
    have : (σ ^ (-k)) s = (σ ^ k) s ↔ (σ ^ (2 * k)) s = s := by
      constructor
      · intro h
        have : (σ ^ (2 * k)) s = (σ ^ k) ((σ ^ k) s) := by
          rw [← Perm.mul_apply, ← zpow_add]; congr 2; exact two_mul _
        rw [this, ← h, ← Perm.mul_apply, ← zpow_add]; simp
      · intro h
        have : (σ ^ (-k)) s = (σ ^ (-k)) ((σ ^ (2 * k)) s) := by rw [h]
        rw [this, ← Perm.mul_apply, ← zpow_add]; congr 2; ring
    rw [this, zpow_apply_eq_iff, hm]
    push_cast
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by linarith⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by rw [hc]; ring⟩
  have hsm : (σ ^ ((m : ℤ) + m)) s = s := by
    rw [zpow_apply_eq_iff, hm]; push_cast; exact dvd_refl _
  refine ⟨(σ ^ (m : ℤ)) s, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [zpow_apply_eq_iff, hm] at h
    have := Int.le_of_dvd (by exact_mod_cast hm0) h
    push_cast at this
    omega
  · rw [hfix]
  · rw [circleSetoid_iff_zpow hα hτ hs]; exact ⟨m, rfl⟩
  · intro y hy hyfix
    rw [circleSetoid_iff_zpow hα hτ hs] at hy
    obtain ⟨k, rfl⟩ := hy
    rw [hfix] at hyfix
    obtain ⟨c, rfl⟩ := hyfix
    rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
    · left
      rw [zpow_apply_eq_iff, hm]
      exact ⟨d, by push_cast; ring⟩
    · right
      have : (σ ^ ((m : ℤ) * (2 * d + 1))) s = (σ ^ (m : ℤ)) ((σ ^ ((m : ℤ) * (2 * d))) s) := by
        rw [← Perm.mul_apply, ← zpow_add]; congr 2; ring
      rw [this]
      congr 1
      rw [zpow_apply_eq_iff, hm]
      exact ⟨d, by push_cast; ring⟩
  · intro ι hια hιτ
    have hcol : ∀ j : ℕ, j < m → ι ((σ ^ (j : ℤ)) s) = ι s := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 : (σ ^ ((j + 1 : ℕ) : ℤ)) s = τ (α ((σ ^ (j : ℤ)) s)) := by
          rw [← Perm.mul_apply τ α, ← hσ, ← Perm.mul_apply, ← zpow_one_add]
          congr 2; push_cast; exact add_comm _ _
        have h2 : τ (α ((σ ^ (j : ℤ)) s)) ≠ α ((σ ^ (j : ℤ)) s) := by
          rw [alpha_zpow_apply hα hτ hs, Ne, hfix]
          intro hdvd
          have hdvd' : (m : ℤ) ∣ ((j : ℤ) + 1) := by
            have := (Int.dvd_neg).mpr hdvd
            simpa [neg_sub, sub_neg_eq_add, add_comm] using this
          have := Int.le_of_dvd (by positivity) hdvd'
          omega
        rw [h1, hιτ _ h2, hια, ih (by omega)]
        simp
    have hs' : (σ ^ (m : ℤ)) s = α ((σ ^ ((m - 1 : ℕ) : ℤ)) s) := by
      rw [alpha_zpow_apply hα hτ hs]
      have : (σ ^ (-(((m - 1 : ℕ) : ℤ)) - 1)) s =
          (σ ^ (-(((m - 1 : ℕ) : ℤ)) - 1)) ((σ ^ ((m : ℤ) + m)) s) := by
        rw [hsm]
      rw [this, ← Perm.mul_apply, ← zpow_add]
      congr 2
      have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [this]; ring
    rw [hs', hια, hcol (m - 1) (by omega)]

end Partner

section TwoEdges

theorem card_two_edges_same (r : Setoid H) {u1 v1 u2 v2 : H} (h1 : r u1 v1)
    (h2 : r u2 v2) :
    Nat.card (Quotient (r ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2)) =
      Nat.card (Quotient r) := by
  rw [Setoid.sup_ofPair_eq_self r h1, Setoid.sup_ofPair_eq_self r h2]

/-- Adding two edges `u1 v1`, `u2 v2` whose ends lie on two classes, each class containing one
end of each edge, lowers the number of classes by one. -/
theorem card_two_edges_cross [Finite H] (r : Setoid H) {u1 v1 u2 v2 : H} (h1 : ¬ r u1 v1)
    (h2 : (r u1 u2 ∧ r v1 v2) ∨ (r u1 v2 ∧ r v1 u2)) :
    Nat.card (Quotient (r ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2)) + 1 =
      Nat.card (Quotient r) := by
  have h3 : (r ⊔ Setoid.ofPair u1 v1) u2 v2 := by
    rw [Setoid.sup_ofPair_rel]
    rcases h2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr (Or.inl ⟨r.symm' h, h'⟩)
    · exact Or.inr (Or.inr ⟨r.symm' h', h⟩)
  rw [Setoid.sup_ofPair_eq_self _ h3, Setoid.card_quotient_sup_ofPair_of_not_rel r h1]

/-- If `τ` agrees with `τ₀` away from four darts, which `τ₀` fixes and `τ` exchanges in two
pairs, then the closed curves of `τ` are those of `τ₀` with two edges added. -/
theorem circleSetoid_eq_sup (α τ₀ τ : H → H) (u1 v1 u2 v2 : H)
    (h0 : ∀ x, x ≠ u1 → x ≠ v1 → x ≠ u2 → x ≠ v2 → τ x = τ₀ x)
    (hfix : τ₀ u1 = u1 ∧ τ₀ v1 = v1 ∧ τ₀ u2 = u2 ∧ τ₀ v2 = v2)
    (hτ : τ u1 = v1 ∧ τ v1 = u1 ∧ τ u2 = v2 ∧ τ v2 = u2) :
    circleSetoid α τ = circleSetoid α τ₀ ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2 := by
  classical
  obtain ⟨f1, f2, f3, f4⟩ := hfix
  obtain ⟨t1, t2, t3, t4⟩ := hτ
  have e1 : Setoid.ofPair u1 v1 ≤
      circleSetoid α τ₀ ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2 :=
    le_sup_right.trans le_sup_left
  have e2 : Setoid.ofPair u2 v2 ≤
      circleSetoid α τ₀ ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2 :=
    le_sup_right
  have e0 : circleSetoid α τ₀ ≤
      circleSetoid α τ₀ ⊔ Setoid.ofPair u1 v1 ⊔ Setoid.ofPair u2 v2 :=
    le_sup_left.trans le_sup_left
  apply le_antisymm
  · apply circleSetoid_le
    · intro x; exact e0 (circleSetoid_left α τ₀ x)
    · intro x
      by_cases hx1 : x = u1
      · subst hx1; rw [t1]; exact e1 (Setoid.ofPair_rel _ _)
      by_cases hx2 : x = v1
      · subst hx2; rw [t2]; exact Setoid.symm' _ (e1 (Setoid.ofPair_rel _ _))
      by_cases hx3 : x = u2
      · subst hx3; rw [t3]; exact e2 (Setoid.ofPair_rel _ _)
      by_cases hx4 : x = v2
      · subst hx4; rw [t4]; exact Setoid.symm' _ (e2 (Setoid.ofPair_rel _ _))
      rw [h0 x hx1 hx2 hx3 hx4]
      exact e0 (circleSetoid_right α τ₀ x)
  · have p1 : Setoid.ofPair u1 v1 ≤ circleSetoid α τ :=
      Setoid.eqvGen_le fun x y h => by
        obtain ⟨rfl, rfl⟩ := h; rw [← t1]; exact circleSetoid_right α τ _
    have p2 : Setoid.ofPair u2 v2 ≤ circleSetoid α τ :=
      Setoid.eqvGen_le fun x y h => by
        obtain ⟨rfl, rfl⟩ := h; rw [← t3]; exact circleSetoid_right α τ _
    refine sup_le (sup_le ?_ p1) p2
    apply circleSetoid_le
    · intro x; exact circleSetoid_left α τ x
    · intro x
      by_cases hx1 : x = u1
      · subst hx1; rw [f1]
      by_cases hx2 : x = v1
      · subst hx2; rw [f2]
      by_cases hx3 : x = u2
      · subst hx3; rw [f3]
      by_cases hx4 : x = v2
      · subst hx4; rw [f4]
      rw [← h0 x hx1 hx2 hx3 hx4]
      exact circleSetoid_right α τ x

end TwoEdges

section Main

variable [Finite H]

/-- **Three transitions, with the crossing removed.** `α` is an involution without fixed points
and `τ₀` an involution whose fixed points are exactly four distinct darts `a b c d` (the crossing
removed). The maps `τ1`, `τ2`, `τ3` agree with `τ₀` elsewhere and pair the four darts as
`{a b | c d}`, `{a c | b d}`, `{a d | b c}`. Then the rest of the diagram joins `a` to exactly one
of `b`, `c`, `d` (and the two others to each other), the pairing that agrees with this has one
closed curve more than each of the other two, and a two-colouring reversed by `α` and by `τ₀`
off its fixed points separates `a` from its partner. -/
theorem three_transitions_aux (α τ₀ : Perm H) (τ1 τ2 τ3 : H → H) (a b c d : H)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x) (hτ₀ : ∀ x, τ₀ (τ₀ x) = x)
    (hfix : ∀ x, τ₀ x = x ↔ x = a ∨ x = b ∨ x = c ∨ x = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ1 x = τ₀ x)
    (h1' : τ1 a = b ∧ τ1 b = a ∧ τ1 c = d ∧ τ1 d = c)
    (h2 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ2 x = τ₀ x)
    (h2' : τ2 a = c ∧ τ2 c = a ∧ τ2 b = d ∧ τ2 d = b)
    (h3 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ3 x = τ₀ x)
    (h3' : τ3 a = d ∧ τ3 d = a ∧ τ3 b = c ∧ τ3 c = b) :
    (circleSetoid α τ₀ a b ∧ ¬ circleSetoid α τ₀ a c ∧ ¬ circleSetoid α τ₀ a d ∧
      circleSetoid α τ₀ c d ∧
      numCircles α τ2 + 1 = numCircles α τ1 ∧ numCircles α τ3 + 1 = numCircles α τ1 ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, τ₀ x ≠ x → ι (τ₀ x) = !ι x) →
        ι b = !ι a)) ∨
    (circleSetoid α τ₀ a c ∧ ¬ circleSetoid α τ₀ a b ∧ ¬ circleSetoid α τ₀ a d ∧
      circleSetoid α τ₀ b d ∧
      numCircles α τ1 + 1 = numCircles α τ2 ∧ numCircles α τ3 + 1 = numCircles α τ2 ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, τ₀ x ≠ x → ι (τ₀ x) = !ι x) →
        ι c = !ι a)) ∨
    (circleSetoid α τ₀ a d ∧ ¬ circleSetoid α τ₀ a b ∧ ¬ circleSetoid α τ₀ a c ∧
      circleSetoid α τ₀ b c ∧
      numCircles α τ1 + 1 = numCircles α τ3 ∧ numCircles α τ2 + 1 = numCircles α τ3 ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) → (∀ x, τ₀ x ≠ x → ι (τ₀ x) = !ι x) →
        ι d = !ι a)) := by
  set r := circleSetoid α τ₀ with hr
  have fa : τ₀ a = a := (hfix a).mpr (Or.inl rfl)
  have fb : τ₀ b = b := (hfix b).mpr (Or.inr (Or.inl rfl))
  have fc : τ₀ c = c := (hfix c).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have fd : τ₀ d = d := (hfix d).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have e1 : circleSetoid α τ1 = r ⊔ Setoid.ofPair a b ⊔ Setoid.ofPair c d :=
    circleSetoid_eq_sup α τ₀ τ1 a b c d h1 ⟨fa, fb, fc, fd⟩ h1'
  have e2 : circleSetoid α τ2 = r ⊔ Setoid.ofPair a c ⊔ Setoid.ofPair b d :=
    circleSetoid_eq_sup α τ₀ τ2 a c b d (fun x xa xc xb xd => h2 x xa xb xc xd)
      ⟨fa, fc, fb, fd⟩ h2'
  have e3 : circleSetoid α τ3 = r ⊔ Setoid.ofPair a d ⊔ Setoid.ofPair b c :=
    circleSetoid_eq_sup α τ₀ τ3 a d b c (fun x xa xd xb xc => h3 x xa xb xc xd)
      ⟨fa, fd, fb, fc⟩ h3'
  have n1 : numCircles α τ1 = Nat.card (Quotient (r ⊔ Setoid.ofPair a b ⊔ Setoid.ofPair c d)) := by
    unfold numCircles; rw [e1]
  have n2 : numCircles α τ2 = Nat.card (Quotient (r ⊔ Setoid.ofPair a c ⊔ Setoid.ofPair b d)) := by
    unfold numCircles; rw [e2]
  have n3 : numCircles α τ3 = Nat.card (Quotient (r ⊔ Setoid.ofPair a d ⊔ Setoid.ofPair b c)) := by
    unfold numCircles; rw [e3]
  obtain ⟨a', ha'ne, ha'fix, ha'rel, ha'uniq, ha'col⟩ := exists_partner hα hαf hτ₀ fa
  -- a free dart is joined to at most one other free dart
  have excl : ∀ {s t u : H}, τ₀ s = s → τ₀ t = t → τ₀ u = u → s ≠ t → s ≠ u → t ≠ u →
      r s t → ¬ r s u := by
    intro s t u fs ft fu hst hsu htu hrst hrsu
    obtain ⟨s', _, _, _, huniq, _⟩ := exists_partner hα hαf hτ₀ fs
    rcases huniq t hrst ft with h | h
    · exact hst h.symm
    · rcases huniq u hrsu fu with h' | h'
      · exact hsu h'.symm
      · exact htu (h.trans h'.symm)
  have partner : ∀ {s : H}, τ₀ s = s → ∃ t, t ≠ s ∧ τ₀ t = t ∧ r s t := by
    intro s fs
    obtain ⟨s', h1, h2, h3, _, _⟩ := exists_partner hα hαf hτ₀ fs
    exact ⟨s', h1, h2, h3⟩
  rcases (hfix a').mp ha'fix with rfl | rfl | rfl | rfl
  · exact absurd rfl ha'ne
  · -- the partner of `a` is `b`
    left
    have hac' : ¬ r a c := excl fa fb fc hab hac hbc ha'rel
    have had' : ¬ r a d := excl fa fb fd hab had hbd ha'rel
    have hcd' : r c d := by
      obtain ⟨t, htne, htfix, htrel⟩ := partner fc
      rcases (hfix t).mp htfix with rfl | rfl | rfl | rfl
      · exact absurd (r.symm' htrel) hac'
      · exact absurd (r.trans' ha'rel (r.symm' htrel)) hac'
      · exact absurd rfl htne
      · exact htrel
    refine ⟨ha'rel, hac', had', hcd', ?_, ?_, ha'col⟩
    · rw [n1, n2, card_two_edges_same r ha'rel hcd']
      exact card_two_edges_cross r hac' (Or.inl ⟨ha'rel, hcd'⟩)
    · rw [n1, n3, card_two_edges_same r ha'rel hcd']
      exact card_two_edges_cross r had' (Or.inl ⟨ha'rel, r.symm' hcd'⟩)
  · -- the partner of `a` is `c`
    right; left
    have hab' : ¬ r a b := excl fa fc fb hac hab hbc.symm ha'rel
    have had' : ¬ r a d := excl fa fc fd hac had hcd ha'rel
    have hbd' : r b d := by
      obtain ⟨t, htne, htfix, htrel⟩ := partner fb
      rcases (hfix t).mp htfix with rfl | rfl | rfl | rfl
      · exact absurd (r.symm' htrel) hab'
      · exact absurd rfl htne
      · exact absurd (r.trans' ha'rel (r.symm' htrel)) hab'
      · exact htrel
    refine ⟨ha'rel, hab', had', hbd', ?_, ?_, ha'col⟩
    · rw [n1, n2, card_two_edges_same r ha'rel hbd']
      exact card_two_edges_cross r hab' (Or.inl ⟨ha'rel, hbd'⟩)
    · rw [n2, n3, card_two_edges_same r ha'rel hbd']
      exact card_two_edges_cross r had' (Or.inr ⟨ha'rel, r.symm' hbd'⟩)
  · -- the partner of `a` is `d`
    right; right
    have hab' : ¬ r a b := excl fa fd fb had hab hbd.symm ha'rel
    have hac' : ¬ r a c := excl fa fd fc had hac hcd.symm ha'rel
    have hbc' : r b c := by
      obtain ⟨t, htne, htfix, htrel⟩ := partner fb
      rcases (hfix t).mp htfix with rfl | rfl | rfl | rfl
      · exact absurd (r.symm' htrel) hab'
      · exact absurd rfl htne
      · exact htrel
      · exact absurd (r.trans' ha'rel (r.symm' htrel)) hab'
    refine ⟨ha'rel, hab', hac', hbc', ?_, ?_, ha'col⟩
    · rw [n1, n3, card_two_edges_same r ha'rel hbc']
      exact card_two_edges_cross r hab' (Or.inr ⟨ha'rel, hbc'⟩)
    · rw [n2, n3, card_two_edges_same r ha'rel hbc']
      exact card_two_edges_cross r hac' (Or.inr ⟨ha'rel, r.symm' hbc'⟩)

/-- **Three transitions at a crossing.** `α` and `τ1` are involutions without fixed points on a
finite set of darts, and `a b c d` are four distinct darts with `τ1 a = b`, `τ1 c = d`. The maps
`τ2`, `τ3` agree with `τ1` away from the four darts and pair them as `{a c | b d}` and
`{a d | b c}`. Then one of the three pairings has exactly one closed curve more than each of the
other two. Moreover `a` and `b` lie on one closed curve of `τ2` unless `τ2` is the pairing with
the most curves; and if `τ1` (resp. `τ3`) has the most curves, every two-colouring of the darts
reversed by `α` and by `τ1` away from the four darts has `ι b ≠ ι a` (resp. `ι d ≠ ι a`). -/
theorem three_transitions_cases (α τ1 τ2 τ3 : H → H) (a b c d : H)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ1 (τ1 x) = x) (hτf : ∀ x, τ1 x ≠ x)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : τ1 a = b ∧ τ1 c = d)
    (h2 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ2 x = τ1 x)
    (h2' : τ2 a = c ∧ τ2 c = a ∧ τ2 b = d ∧ τ2 d = b)
    (h3 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ3 x = τ1 x)
    (h3' : τ3 a = d ∧ τ3 d = a ∧ τ3 b = c ∧ τ3 c = b) :
    (numCircles α τ2 + 1 = numCircles α τ1 ∧ numCircles α τ3 + 1 = numCircles α τ1 ∧
      circleSetoid α τ2 a b ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) →
        (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → ι (τ1 x) = !ι x) → ι b = !ι a)) ∨
    (numCircles α τ1 + 1 = numCircles α τ2 ∧ numCircles α τ3 + 1 = numCircles α τ2 ∧
      ¬ circleSetoid α τ2 a b) ∨
    (numCircles α τ1 + 1 = numCircles α τ3 ∧ numCircles α τ2 + 1 = numCircles α τ3 ∧
      circleSetoid α τ2 a b ∧
      (∀ ι : H → Bool, (∀ x, ι (α x) = !ι x) →
        (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → ι (τ1 x) = !ι x) → ι d = !ι a)) := by
  classical
  obtain ⟨h1a, h1c⟩ := h1
  have h1b : τ1 b = a := by rw [← h1a, hτ]
  have h1d : τ1 d = c := by rw [← h1c, hτ]
  -- the crossing removed
  let f : H → H := fun x => if x = a ∨ x = b ∨ x = c ∨ x = d then x else τ1 x
  have hfS : ∀ x, (x = a ∨ x = b ∨ x = c ∨ x = d) → f x = x := fun x hx => if_pos hx
  have hfN : ∀ x, ¬ (x = a ∨ x = b ∨ x = c ∨ x = d) → f x = τ1 x := fun x hx => if_neg hx
  have hτS : ∀ x, ¬ (x = a ∨ x = b ∨ x = c ∨ x = d) → ¬ (τ1 x = a ∨ τ1 x = b ∨ τ1 x = c ∨ τ1 x = d) := by
    intro x hx hx'
    apply hx
    rcases hx' with h | h | h | h
    · right; left; rw [← hτ x, h, h1a]
    · left; rw [← hτ x, h, h1b]
    · right; right; right; rw [← hτ x, h, h1c]
    · right; right; left; rw [← hτ x, h, h1d]
  have hf : Function.Involutive f := by
    intro x
    by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d
    · rw [hfS x hx, hfS x hx]
    · rw [hfN x hx, hfN _ (hτS x hx), hτ]
  have hfix : ∀ x, (hf.toPerm f) x = x ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    constructor
    · intro h
      by_contra hx
      exact hτf x (by rw [← hfN x hx]; exact h)
    · exact hfS x
  have hoff : ∀ (τ : H → H), (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ x = τ1 x) →
      ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ x = (hf.toPerm f) x := by
    intro τ h x xa xb xc xd
    rw [h x xa xb xc xd]
    exact (hfN x (by tauto)).symm
  have key := three_transitions_aux (Function.Involutive.toPerm α hα) (hf.toPerm f) τ1 τ2 τ3
    a b c d hα hαf hf hfix hab hac had hbc hbd hcd
    (hoff τ1 fun _ _ _ _ _ => rfl) ⟨h1a, h1b, h1c, h1d⟩ (hoff τ2 h2) h2' (hoff τ3 h3) h3'
  have hαcoe : ⇑(Function.Involutive.toPerm α hα) = α := rfl
  rw [hαcoe] at key
  have hcol : ∀ ι : H → Bool,
      (∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → ι (τ1 x) = !ι x) →
      ∀ x, (hf.toPerm f) x ≠ x → ι ((hf.toPerm f) x) = !ι x := by
    intro ι h x hx
    have hx' : ¬ (x = a ∨ x = b ∨ x = c ∨ x = d) := fun h' => hx ((hfix x).mpr h')
    have : (hf.toPerm f) x = τ1 x := hfN x hx'
    rw [this]
    exact h x (by tauto) (by tauto) (by tauto) (by tauto)
  have hle : circleSetoid α (hf.toPerm f) ≤ circleSetoid α τ2 := by
    apply circleSetoid_le
    · intro x; exact circleSetoid_left α τ2 x
    · intro x
      by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d
      · have : (hf.toPerm f) x = x := hfS x hx
        rw [this]
      · have : (hf.toPerm f) x = τ2 x := by
          rw [h2 x (by tauto) (by tauto) (by tauto) (by tauto)]; exact hfN x hx
        rw [this]; exact circleSetoid_right α τ2 x
  rcases key with ⟨rab, _, _, _, n1, n2, col⟩ | ⟨rac, nab, _, rbd, n1, n2, _⟩ |
    ⟨rad, _, _, _, n1, n2, col⟩
  · exact Or.inl ⟨n1, n2, hle rab, fun ι h h' => col ι h (hcol ι h')⟩
  · refine Or.inr (Or.inl ⟨n1, n2, ?_⟩)
    have e2 : circleSetoid α τ2 = circleSetoid α (hf.toPerm f) := by
      rw [circleSetoid_eq_sup α (hf.toPerm f) τ2 a c b d
        (fun x xa xc xb xd => hoff τ2 h2 x xa xb xc xd)
        ⟨hfS a (by tauto), hfS c (by tauto), hfS b (by tauto), hfS d (by tauto)⟩ h2',
        Setoid.sup_ofPair_eq_self _ rac, Setoid.sup_ofPair_eq_self _ rbd]
    rw [e2]; exact nab
  · refine Or.inr (Or.inr ⟨n1, n2, ?_, fun ι h h' => col ι h (hcol ι h')⟩)
    have hbd' : circleSetoid α τ2 b d := by
      have := circleSetoid_right α τ2 b
      rwa [h2'.2.2.1] at this
    exact Setoid.trans' _ (hle rad) (Setoid.symm' _ hbd')

/-- **The three-term identity.** In the situation of `three_transitions_cases`, the signed
counts `(-2) ^ (number of closed curves)` of the three pairings at a crossing add up to zero. -/
theorem three_transitions (α τ1 τ2 τ3 : H → H) (a b c d : H)
    (hα : ∀ x, α (α x) = x) (hαf : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ1 (τ1 x) = x) (hτf : ∀ x, τ1 x ≠ x)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : τ1 a = b ∧ τ1 c = d)
    (h2 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ2 x = τ1 x)
    (h2' : τ2 a = c ∧ τ2 c = a ∧ τ2 b = d ∧ τ2 d = b)
    (h3 : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → τ3 x = τ1 x)
    (h3' : τ3 a = d ∧ τ3 d = a ∧ τ3 b = c ∧ τ3 c = b) :
    (-2 : ℤ) ^ numCircles α τ1 + (-2) ^ numCircles α τ2 + (-2) ^ numCircles α τ3 = 0 := by
  rcases three_transitions_cases α τ1 τ2 τ3 a b c d hα hαf hτ hτf hab hac had hbc hbd hcd
    h1 h2 h2' h3 h3' with ⟨n1, n2, _⟩ | ⟨n1, n2, _⟩ | ⟨n1, n2, _⟩
  · have e : numCircles α τ3 = numCircles α τ2 := by omega
    rw [← n1, e, pow_succ]; ring
  · have e : numCircles α τ3 = numCircles α τ1 := by omega
    rw [← n1, e, pow_succ]; ring
  · have e : numCircles α τ2 = numCircles α τ1 := by omega
    rw [← n1, e, pow_succ]; ring

end Main

end StateCircles
