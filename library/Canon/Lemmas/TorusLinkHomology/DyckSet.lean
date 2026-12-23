import Canon.TorusLinkHomology.DyckPath
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rational Dyck paths as sets of levels

For coprime `m` and `n` the lattice points `(x, y)` with `0 ≤ x < m` have pairwise different
levels `m * y - n * x`. The region under an `(m, n)`-Dyck path is therefore recorded by the set of
the positive levels of its lattice points in the strip `0 ≤ x < m`, `1 ≤ y`. In this model a step
down lowers the level by `m` and a step to the right lowers it by `n`, and the sets that arise
are characterised by a closure condition, `RationalDyck.IsDyckSet`.

## Main definitions

* `RationalDyck.IsDyckSet m n S`: the finite set `S` of natural numbers is the set of levels under
  an `(m, n)`-Dyck path.
* `RationalDyck.dyckSets m n`: the finite set of these sets.
* `RationalDyck.levelSet m n π`: the set of levels under the path `π`.
-/

namespace RationalDyck

/-- The set `S` of natural numbers is an `(m, n)`-Dyck set: it consists of positive numbers,
contains every positive number below `m + n` but not `m + n` itself, and with a number above `m`
(above `n`) it contains the number that is smaller by `m` (by `n`). For coprime `m` and `n` these
are the sets of levels of the lattice points under an `(m, n)`-Dyck path. -/
def IsDyckSet (m n : ℕ) (S : Finset ℕ) : Prop :=
  0 ∉ S ∧ (∀ j, 0 < j → j < m + n → j ∈ S) ∧ m + n ∉ S ∧
    (∀ j, 0 < j → j + m ∈ S → j ∈ S) ∧ (∀ j, 0 < j → j + n ∈ S → j ∈ S)

open scoped Classical in
/-- The finite set of the `(m, n)`-Dyck sets that lie in the interval from `1` to `m * n`; for
coprime `m` and `n` these are all of them. -/
noncomputable def dyckSets (m n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 (m * n)).powerset.filter (IsDyckSet m n)

/-- The set of levels under a path `π`: the levels of the lattice points `(x, y)` with
`0 ≤ x < m`, `1 ≤ y ≤ n` and positive level that lie on or below the path, in the sense that the
path passes through a point `(x, h)` with `y ≤ h`. -/
def levelSet (m n : ℕ) (π : List (ℕ × ℕ)) : Finset ℕ :=
  ((Finset.range m ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    0 < level m n p ∧ ∃ i ≤ π.length, (vertex π i).1 = p.1 ∧ p.2 ≤ (vertex π i).2).image
      fun p => (level m n p).toNat

/-- Membership in `dyckSets m n` spelled out. -/
theorem mem_dyckSets_iff {m n : ℕ} {S : Finset ℕ} :
    S ∈ dyckSets m n ↔ S ⊆ Finset.Icc 1 (m * n) ∧ IsDyckSet m n S := by
  classical
  rw [dyckSets, Finset.mem_filter, Finset.mem_powerset]

namespace IsDyckSet

variable {m n : ℕ} {S : Finset ℕ}

/-- A Dyck set contains no number that is not positive. -/
theorem pos (h : IsDyckSet m n S) {j : ℕ} (hj : j ∈ S) : 0 < j :=
  Nat.pos_of_ne_zero fun h0 => h.1 (h0 ▸ hj)

/-- A Dyck set is closed under lowering by a multiple of `m`, as long as the result is
positive. -/
theorem sub_mul_left (h : IsDyckSet m n S) {j : ℕ} (e : ℕ) (hj : 0 < j) (hS : j + m * e ∈ S) :
    j ∈ S := by
  induction e with
  | zero => simpa using hS
  | succ e ih =>
    refine ih (h.2.2.2.1 (j + m * e) (by omega) ?_)
    rwa [Nat.mul_succ, ← Nat.add_assoc] at hS

/-- A Dyck set is closed under lowering by a multiple of `n`, as long as the result is
positive. -/
theorem sub_mul_right (h : IsDyckSet m n S) {j : ℕ} (e : ℕ) (hj : 0 < j) (hS : j + n * e ∈ S) :
    j ∈ S := by
  induction e with
  | zero => simpa using hS
  | succ e ih =>
    refine ih (h.2.2.2.2 (j + n * e) (by omega) ?_)
    rwa [Nat.mul_succ, ← Nat.add_assoc] at hS

/-- A Dyck set contains no number of the form `m * (y + 1) + n`: these are the levels of the
points to the left of the strip. -/
theorem mul_add_not_mem (h : IsDyckSet m n S) (y : ℕ) : m * (y + 1) + n ∉ S := fun hS => by
  have hpos : 0 < m + n := by
    rcases Nat.eq_zero_or_pos (m + n) with h0 | h0
    · have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm hn
      exact absurd (by simpa using hS) h.1
    · exact h0
  refine h.2.2.1 (h.sub_mul_left y hpos ?_)
  rw [Nat.mul_succ] at hS
  rwa [show m + n + m * y = m * y + m + n by omega]

/-- A Dyck set contains no number of the form `n * (x + 1) + m`: these are the levels of the
points above the box. -/
theorem mul_add_not_mem' (h : IsDyckSet m n S) (x : ℕ) : n * (x + 1) + m ∉ S := fun hS => by
  have hpos : 0 < m + n := by
    rcases Nat.eq_zero_or_pos (m + n) with h0 | h0
    · have hm : m = 0 := by omega
      have hn : n = 0 := by omega
      subst hm hn
      exact absurd (by simpa using hS) h.1
    · exact h0
  refine h.2.2.1 (h.sub_mul_right x hpos ?_)
  rw [Nat.mul_succ] at hS
  rwa [show m + n + n * x = n * x + n + m by omega]

/-- The notion of a Dyck set is symmetric in `m` and `n`. -/
theorem symm (h : IsDyckSet m n S) : IsDyckSet n m S :=
  ⟨h.1, fun j h1 h2 => h.2.1 j h1 (by omega), by rw [Nat.add_comm]; exact h.2.2.1, h.2.2.2.2,
    h.2.2.2.1⟩

/-- For coprime `m` and `n` a Dyck set has no element above `m * n`. -/
theorem le_mul (h : IsDyckSet m n S) (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) {j : ℕ}
    (hj : j ∈ S) : j ≤ m * n := by
  by_contra hcon
  have e : m.pred * n.pred + m + n = m * n + 1 := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel]
    ring
  have h1 : m.pred * n.pred ≤ j - m - n := by omega
  have hge : m + n ≤ j := by omega
  obtain ⟨a, b, hab⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le m n (j - m - n)
    (by rw [Nat.Coprime.gcd_eq_one hmn]; exact one_dvd _) h1
  have e : j = m + n + n * b + m * a := by
    have : a * m + b * n = j - m - n := hab
    rw [mul_comm a m, mul_comm b n] at this
    omega
  rw [e] at hj
  exact h.2.2.1 (h.sub_mul_right b (by omega) (h.sub_mul_left a (by omega) hj))

/-- For coprime `m` and `n`, if a Dyck set contains a positive number `j` together with `j + n`,
then among the `m - 1` numbers after `j` there is one that lies in the set while its shift by `n`
does not: the line through a lattice point under the path that has a neighbour under the path on
its left crosses a vertical step of the path on the left of that point. -/
theorem exists_mem_add_not_mem (h : IsDyckSet m n S) (hm : 0 < m) (hmn : Nat.Coprime m n) {j : ℕ}
    (hj : j ∈ S) (hjn : j + n ∈ S) : ∃ i, j < i ∧ i < j + m ∧ i ∈ S ∧ i + n ∉ S := by
  by_contra hcon
  have hall : ∀ i, j ≤ i → i < j + m → i ∈ S → i + n ∈ S := by
    intro i h1 h2 h3
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact hjn
    · by_contra h4
      exact hcon ⟨i, h1', h2, h3, h4⟩
  have hj0 : 0 < j := h.pos hj
  -- every number of the window that is congruent to `j + s * n` lies in the set
  have key : ∀ s u : ℕ, j ≤ u → u < j + m → u % m = (j + s * n) % m → u ∈ S := by
    intro s
    induction s with
    | zero =>
      intro u h1 h2 h3
      have : u = j := by
        rw [Nat.zero_mul, Nat.add_zero] at h3
        have h4 : (u - j) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h3
        have h5 : m ∣ u - j := Nat.dvd_of_mod_eq_zero h4
        have h6 : u - j < m := by omega
        have := Nat.eq_zero_of_dvd_of_lt h5 h6
        omega
      rw [this]
      exact hj
    | succ s ih =>
      intro u h1 h2 h3
      set u' := j + (s * n) % m with hu'
      have hu'1 : u' < j + m := by
        have := Nat.mod_lt (s * n) hm
        omega
      have hu'2 : u' % m = (j + s * n) % m := by
        rw [hu', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h4 : u' + n ∈ S := hall u' (by omega) hu'1 (ih u' (by omega) hu'1 hu'2)
      have h5 : u % m = (u' + n) % m := by
        rw [h3, Nat.add_mod u' n, hu'2, ← Nat.add_mod, Nat.succ_mul]
        congr 1
        ring
      have h6 : u ≤ u' + n := by
        by_contra h7
        have h8 : (u - (u' + n)) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h5
        have h9 : m ∣ u - (u' + n) := Nat.dvd_of_mod_eq_zero h8
        have h10 : u - (u' + n) < m := by omega
        have := Nat.eq_zero_of_dvd_of_lt h9 h10
        omega
      have h8 : (u' + n - u) % m = 0 := Nat.sub_mod_eq_zero_of_mod_eq h5.symm
      obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero h8
      have h9 : u' + n = u + m * e := by omega
      rw [h9] at h4
      exact h.sub_mul_left e (by omega) h4
  -- a multiple of `m` in the window
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, m ∣ j + s * n := by
    obtain ⟨x, hx⟩ := (ZMod.isUnit_iff_coprime n m).2 hmn.symm
    refine ⟨((-(j : ZMod m)) * ((x⁻¹ : (ZMod m)ˣ) : ZMod m)).val, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← hx, mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
  set y := (j + m - 1) / m with hy
  have hy1 : j ≤ m * y := by
    have := Nat.div_add_mod (j + m - 1) m
    have := Nat.mod_lt (j + m - 1) hm
    rw [← hy] at *
    omega
  have hy2 : m * y < j + m := by
    have := Nat.div_mul_le_self (j + m - 1) m
    rw [← hy, mul_comm] at this
    omega
  have hy3 : (m * y) % m = (j + s * n) % m := by
    rw [Nat.mul_mod_right, Nat.mod_eq_zero_of_dvd hs]
  have hy4 : m * y ∈ S := key s (m * y) hy1 hy2 hy3
  have hy5 : m * y + n ∈ S := hall _ hy1 hy2 hy4
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0] at hy1; omega
    · exact h0
  obtain ⟨y', hy'⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  rw [hy'] at hy5
  exact h.mul_add_not_mem y' hy5

/-- Adding the number `j + m + n` to a Dyck set that contains `j + m` and `j + n`, for positive
`j`, gives a Dyck set: a unit square is added to the region under the path at an inner vertex. -/
theorem insert (h : IsDyckSet m n S) {j : ℕ} (hj : 0 < j) (hjm : j + m ∈ S) (hjn : j + n ∈ S) :
    IsDyckSet m n (insert (j + m + n) S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_insert, not_or]
    exact ⟨by omega, h.1⟩
  · intro i h1 h2
    exact Finset.mem_insert_of_mem (h.2.1 i h1 h2)
  · rw [Finset.mem_insert, not_or]
    exact ⟨by omega, h.2.2.1⟩
  · intro i h1 h2
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · have : i = j + n := by omega
      rw [this]
      exact Finset.mem_insert_of_mem hjn
    · exact Finset.mem_insert_of_mem (h.2.2.2.1 i h1 h3)
  · intro i h1 h2
    rcases Finset.mem_insert.1 h2 with h3 | h3
    · have : i = j + m := by omega
      rw [this]
      exact Finset.mem_insert_of_mem hjm
    · exact Finset.mem_insert_of_mem (h.2.2.2.2 i h1 h3)

end IsDyckSet

end RationalDyck
