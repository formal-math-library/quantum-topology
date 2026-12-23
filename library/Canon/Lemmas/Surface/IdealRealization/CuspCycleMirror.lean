/-
Cycles of a permutation that is reversed by an involution exchanging a subset with its complement.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspCycle

/-!
# Cycles of a permutation with a reflection

The double of a family of ideal triangles glued along some of their sides is made of the
triangles and of their mirror images, glued along the sides that were left free.  The corners of
the double are permuted by the passage to the next corner around a vertex, and the mirror image
reverses this permutation.  A cycle of corners around a vertex on the boundary of the original
surface passes through the corners of the original triangles, then through their mirror images
in the opposite order.  This file proves this for an arbitrary permutation `σ` of a finite type
with a reflection `μ` and a subset `A`, the corners of the original triangles.

## Main definitions

* `Surface.CuspCycle.IsReflection σ μ A`: the involution `μ` reverses `σ`, exchanges `A` with its
  complement, and `σ` leaves `A` or its complement only along `μ`.
* `Surface.CuspCycle.IsMixed σ μ A c`: the cycle of `c` has a point of `A` that follows its
  mirror image.
* `Surface.CuspCycle.origin σ μ A c`: such a point, the same for all points of the cycle.
* `Surface.CuspCycle.pos σ μ A c`: the number of steps from the origin to `c`.

## Main statements

* `Surface.CuspCycle.IsReflection.exists_half`: a mixed cycle has an even length `2 m`; the first
  `m` points from the origin are in `A`, the next `m` points are not.
* `Surface.CuspCycle.IsReflection.exists_origin`: a cycle with a point in `A` and a point outside
  `A` is mixed.
* `Surface.CuspCycle.IsReflection.mem_iff_two_mul_pos_lt`: on a mixed cycle, the points of `A`
  are those of the first half.
-/

open Function

namespace Surface

namespace CuspCycle

variable {C : Type*}

/-- A *reflection* of a permutation `σ` with respect to a subset `A`: an involution `μ` that
conjugates `σ` to its inverse and exchanges `A` with its complement, such that `σ` passes from
`A` to its complement, or back, only from a point to its mirror image. -/
structure IsReflection (σ : Equiv.Perm C) (μ : C → C) (A : Set C) : Prop where
  /-- The reflection is an involution. -/
  invol : ∀ c, μ (μ c) = c
  /-- The reflection conjugates the permutation to its inverse. -/
  conj : ∀ c, σ (μ (σ c)) = μ c
  /-- The reflection exchanges the subset with its complement. -/
  mem_iff : ∀ c, μ c ∈ A ↔ c ∉ A
  /-- The permutation leaves the subset or its complement only along the reflection. -/
  step : ∀ c, (σ c ∈ A ↔ c ∈ A) ∨ σ c = μ c

section Half

variable [Finite C] {σ : Equiv.Perm C} {μ : C → C} {A : Set C}

omit [Finite C] in
/-- If the point `c₀` follows its mirror image, the mirror image of the point `k` steps after
`c₀` lies `k + 1` steps before `c₀`. -/
theorem IsReflection.iterate_succ_mirror_iterate (h : IsReflection σ μ A) {c₀ : C}
    (h₀ : σ (μ c₀) = c₀) (k : ℕ) : σ^[k + 1] (μ (σ^[k] c₀)) = c₀ := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply' σ k c₀, h.conj]
    exact ih

/-- **A cycle through a point of `A` that follows its mirror image.**  Its length is an even
number `2 m`; the `m` points from `c₀` on are in `A`, and the `m` points after them are not. -/
theorem IsReflection.exists_half (h : IsReflection σ μ A) {c₀ : C} (hA : c₀ ∈ A)
    (h₀ : σ (μ c₀) = c₀) :
    ∃ m, 0 < m ∧ per σ c₀ = 2 * m ∧ (∀ k < m, σ^[k] c₀ ∈ A) ∧
      ∀ k, m ≤ k → k < 2 * m → σ^[k] c₀ ∉ A := by
  classical
  have hp := per_pos σ c₀
  have hnot : ∀ c, c ∈ A → μ c ∉ A := fun c hc hμ => (h.mem_iff c).1 hμ hc
  -- the point before `c₀` is its mirror image
  have hprev : σ^[per σ c₀ - 1] c₀ = μ c₀ := by
    apply σ.injective
    rw [← iterate_succ_apply' σ, h₀]
    have e : (per σ c₀ - 1).succ = per σ c₀ := by omega
    rw [e, iterate_per]
  have hex : ∃ k, σ^[k] c₀ ∉ A := ⟨per σ c₀ - 1, by rw [hprev]; exact hnot c₀ hA⟩
  have hm1 : σ^[Nat.find hex] c₀ ∉ A := Nat.find_spec hex
  have hm2 : ∀ k < Nat.find hex, σ^[k] c₀ ∈ A := fun k hk => not_not.1 (Nat.find_min hex hk)
  generalize Nat.find hex = m at hm1 hm2
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm1
      exact absurd hA hm1
    · exact h0
  -- the step out of `A` is the reflection
  have hstep : σ^[m] c₀ = μ (σ^[m - 1] c₀) := by
    have h1 : σ^[m] c₀ = σ (σ^[m - 1] c₀) := by
      rw [← iterate_succ_apply' σ]
      congr 1
      omega
    rcases h.step (σ^[m - 1] c₀) with h2 | h2
    · rw [← h1] at h2
      exact absurd (h2.2 (hm2 (m - 1) (by omega))) hm1
    · rw [h1, h2]
  have h2m : σ^[2 * m] c₀ = c₀ := by
    have h1 := h.iterate_succ_mirror_iterate h₀ (m - 1)
    rw [← hstep, ← iterate_add_apply] at h1
    have e : m - 1 + 1 + m = 2 * m := by omega
    rwa [e] at h1
  have hdvd : per σ c₀ ∣ 2 * m := IsPeriodicPt.minimalPeriod_dvd h2m
  have hgt : m < per σ c₀ := by
    by_contra hle
    push Not at hle
    have h1 : σ^[per σ c₀ - 1] c₀ ∈ A := hm2 _ (by omega)
    rw [hprev] at h1
    exact hnot c₀ hA h1
  have hper : per σ c₀ = 2 * m := by
    obtain ⟨d, hd⟩ := hdvd
    rcases d with _ | _ | d
    · omega
    · omega
    · exfalso
      have : per σ c₀ * (d + 1 + 1) ≥ per σ c₀ * 2 := Nat.mul_le_mul_left _ (by omega)
      omega
  refine ⟨m, hmpos, hper, hm2, fun k hk1 hk2 => ?_⟩
  have h1 := h.iterate_succ_mirror_iterate h₀ (2 * m - 1 - k)
  have h3 : σ^[2 * m - 1 - k + 1] (σ^[k] c₀) = c₀ := by
    rw [← iterate_add_apply]
    have e : 2 * m - 1 - k + 1 + k = 2 * m := by omega
    rw [e, h2m]
  have h4 : σ^[k] c₀ = μ (σ^[2 * m - 1 - k] c₀) :=
    (σ.injective.iterate _) (h3.trans h1.symm)
  rw [h4]
  exact hnot _ (hm2 _ (by omega))

/-- **A cycle with a point in `A` and a point outside `A`** has a point of `A` that follows its
mirror image. -/
theorem IsReflection.exists_origin (h : IsReflection σ μ A) {c c' : C} (hc : c ∈ A)
    (hc' : c' ∉ A) (hb : base σ c' = base σ c) :
    ∃ c₀, base σ c₀ = base σ c ∧ c₀ ∈ A ∧ σ (μ c₀) = c₀ := by
  obtain ⟨n, hn⟩ := ((base_eq_iff σ).1 hb).exists_nat_pow_eq
  have key : ∀ (n : ℕ) (y : C), y ∉ A → σ^[n] y ∈ A →
      ∃ c₀, base σ c₀ = base σ y ∧ c₀ ∈ A ∧ σ (μ c₀) = c₀ := by
    intro n
    induction n with
    | zero =>
      intro y hy hy'
      exact absurd hy' hy
    | succ n ih =>
      intro y hy hy'
      rw [iterate_succ_apply] at hy'
      by_cases hσ : σ y ∈ A
      · rcases h.step y with h1 | h1
        · exact absurd (h1.1 hσ) hy
        · refine ⟨σ y, base_apply σ y, hσ, ?_⟩
          rw [h1, h.invol]
          exact h1
      · obtain ⟨c₀, h1, h2, h3⟩ := ih (σ y) hσ hy'
        exact ⟨c₀, h1.trans (base_apply σ y), h2, h3⟩
  obtain ⟨c₀, h1, h2, h3⟩ := key n c' hc' (by rw [Equiv.Perm.iterate_eq_pow, hn]; exact hc)
  exact ⟨c₀, h1.trans hb, h2, h3⟩

end Half

/-! ### The origin of a mixed cycle and the positions counted from it -/

section Origin

variable [Finite C] (σ : Equiv.Perm C) (μ : C → C) (A : Set C)

/-- The cycle of `c` is *mixed*: it has a point of `A` that follows its mirror image. -/
def IsMixed (c : C) : Prop :=
  ∃ c₀, base σ c₀ = base σ c ∧ c₀ ∈ A ∧ σ (μ c₀) = c₀

open Classical in
/-- A point of `A` that follows its mirror image in the cycle with base point `b`, if there is
one, and `b` otherwise. -/
noncomputable def originOfBase (b : C) : C :=
  if h : ∃ c₀, base σ c₀ = b ∧ c₀ ∈ A ∧ σ (μ c₀) = c₀ then h.choose else b

/-- The *origin* of the cycle of `c`: a point of `A` that follows its mirror image, if the cycle
is mixed.  It is the same for all points of the cycle. -/
noncomputable def origin (c : C) : C :=
  originOfBase σ μ A (base σ c)

/-- The *position* of `c` counted from the origin of its cycle. -/
noncomputable def pos (c : C) : ℕ :=
  (idx σ c + per σ c - idx σ (origin σ μ A c)) % per σ c

variable {σ μ A}

omit [Finite C] in
/-- Whether the cycle of a point is mixed depends only on the cycle. -/
theorem isMixed_congr {c c' : C} (hb : base σ c = base σ c') :
    IsMixed σ μ A c ↔ IsMixed σ μ A c' := by
  unfold IsMixed
  rw [hb]

omit [Finite C] in
/-- Two points of one cycle have the same origin. -/
theorem origin_congr {c c' : C} (hb : base σ c = base σ c') :
    origin σ μ A c = origin σ μ A c' := by
  unfold origin
  rw [hb]

omit [Finite C] in
/-- The origin of a mixed cycle is a point of the cycle, in `A`, that follows its mirror
image. -/
theorem IsMixed.origin_spec {c : C} (h : IsMixed σ μ A c) :
    base σ (origin σ μ A c) = base σ c ∧ origin σ μ A c ∈ A ∧
      σ (μ (origin σ μ A c)) = origin σ μ A c := by
  have h' : ∃ c₀, base σ c₀ = base σ c ∧ c₀ ∈ A ∧ σ (μ c₀) = c₀ := h
  unfold origin originOfBase
  rw [dif_pos h']
  exact Classical.choose_spec h'

/-- The position counted from the origin is less than the length of the cycle. -/
theorem pos_lt (c : C) : pos σ μ A c < per σ c :=
  Nat.mod_lt _ (per_pos σ c)

/-- A point of a mixed cycle is reached from the origin in as many steps as its position
says. -/
theorem IsMixed.iterate_pos {c : C} (h : IsMixed σ μ A c) :
    σ^[pos σ μ A c] (origin σ μ A c) = c := by
  obtain ⟨hb, -, -⟩ := h.origin_spec
  have hper : per σ (origin σ μ A c) = per σ c := per_eq_of_base_eq σ hb
  have hlt := idx_lt σ (origin σ μ A c)
  have h1 : σ^[pos σ μ A c] (origin σ μ A c) =
      σ^[idx σ c + per σ c - idx σ (origin σ μ A c)] (origin σ μ A c) := by
    unfold pos
    rw [← hper]
    exact iterate_mod_minimalPeriod_eq
  have e : idx σ c + per σ c - idx σ (origin σ μ A c) + idx σ (origin σ μ A c) =
      idx σ c + per σ (base σ c) := by
    rw [per_base]
    omega
  have h0 : σ^[idx σ (origin σ μ A c)] (base σ c) = origin σ μ A c := by
    rw [← hb, iterate_idx]
  rw [h1]
  calc σ^[idx σ c + per σ c - idx σ (origin σ μ A c)] (origin σ μ A c)
      = σ^[idx σ c + per σ c - idx σ (origin σ μ A c)]
          (σ^[idx σ (origin σ μ A c)] (base σ c)) := by rw [h0]
    _ = σ^[idx σ c + per σ (base σ c)] (base σ c) := by rw [← iterate_add_apply, e]
    _ = c := by rw [iterate_add_apply, iterate_per, iterate_idx]

/-- The number of steps, less than the length of the cycle, from the origin to a point is the
position of the point. -/
theorem IsMixed.pos_eq_of_iterate {c : C} (h : IsMixed σ μ A c) {k : ℕ} (hk : k < per σ c)
    (hc : σ^[k] (origin σ μ A c) = c) : pos σ μ A c = k := by
  obtain ⟨hb, -, -⟩ := h.origin_spec
  have hper : per σ (origin σ μ A c) = per σ c := per_eq_of_base_eq σ hb
  have h1 : σ^[pos σ μ A c] (origin σ μ A c) = σ^[k] (origin σ μ A c) := by
    rw [h.iterate_pos, hc]
  have h2 := modEq_of_iterate_eq σ h1
  rw [hper] at h2
  exact Nat.ModEq.eq_of_lt_of_lt h2 (pos_lt c) hk

/-- The position in the cycle is the position of the origin plus the position counted from the
origin, modulo the length of the cycle. -/
theorem IsMixed.idx_modEq {c : C} (h : IsMixed σ μ A c) :
    idx σ c ≡ idx σ (origin σ μ A c) + pos σ μ A c [MOD per σ c] := by
  obtain ⟨hb, -, -⟩ := h.origin_spec
  have hper : per σ (origin σ μ A c) = per σ c := per_eq_of_base_eq σ hb
  have hlt := idx_lt σ (origin σ μ A c)
  rw [hper] at hlt
  have h1 : pos σ μ A c ≡ idx σ c + per σ c - idx σ (origin σ μ A c) [MOD per σ c] :=
    Nat.mod_modEq _ _
  have h2 := h1.add_left (idx σ (origin σ μ A c))
  have e : idx σ (origin σ μ A c) + (idx σ c + per σ c - idx σ (origin σ μ A c)) =
      idx σ c + per σ c := by omega
  rw [e] at h2
  exact (h2.trans (Nat.add_modEq_right)).symm

/-- The length of a mixed cycle is even. -/
theorem IsReflection.even_per (hr : IsReflection σ μ A) {c : C} (h : IsMixed σ μ A c) :
    Even (per σ c) := by
  obtain ⟨hb, hA, h₀⟩ := h.origin_spec
  obtain ⟨m, -, hper, -, -⟩ := hr.exists_half hA h₀
  rw [← per_eq_of_base_eq σ hb, hper]
  exact even_two_mul m

/-- **On a mixed cycle, the points of `A` are those of the first half**, counted from the
origin. -/
theorem IsReflection.mem_iff_two_mul_pos_lt (hr : IsReflection σ μ A) {c : C}
    (h : IsMixed σ μ A c) : c ∈ A ↔ 2 * pos σ μ A c < per σ c := by
  obtain ⟨hb, hA, h₀⟩ := h.origin_spec
  obtain ⟨m, -, hper, hin, hout⟩ := hr.exists_half hA h₀
  have hper' : per σ c = 2 * m := by rw [← per_eq_of_base_eq σ hb, hper]
  have hlt := pos_lt (σ := σ) (μ := μ) (A := A) c
  have hc := h.iterate_pos
  rw [hper']
  constructor
  · intro hcA
    by_contra hle
    have h1 := hout (pos σ μ A c) (by omega) (by omega)
    rw [hc] at h1
    exact h1 hcA
  · intro hlt'
    have h1 := hin (pos σ μ A c) (by omega)
    rwa [hc] at h1

/-- A point of `A` that follows its mirror image is at the position `0` of its cycle. -/
theorem IsReflection.pos_eq_zero (hr : IsReflection σ μ A) {c : C} (hcA : c ∈ A)
    (hc : σ (μ c) = c) : pos σ μ A c = 0 := by
  have h : IsMixed σ μ A c := ⟨c, rfl, hcA, hc⟩
  obtain ⟨hb, hA, h₀⟩ := h.origin_spec
  obtain ⟨m, -, hper, hin, -⟩ := hr.exists_half hA h₀
  have hper' : per σ c = 2 * m := by rw [← per_eq_of_base_eq σ hb, hper]
  have h2 := (hr.mem_iff_two_mul_pos_lt h).1 hcA
  by_contra hne
  have h3 : σ^[pos σ μ A c - 1] (origin σ μ A c) ∈ A := hin _ (by omega)
  have h4 : σ (σ^[pos σ μ A c - 1] (origin σ μ A c)) = c := by
    rw [← iterate_succ_apply' σ]
    have e : (pos σ μ A c - 1).succ = pos σ μ A c := by omega
    rw [e, h.iterate_pos]
  have h5 : σ^[pos σ μ A c - 1] (origin σ μ A c) = μ c := σ.injective (h4.trans hc.symm)
  rw [h5] at h3
  exact (hr.mem_iff c).1 h3 hcA

/-- A point of `A` followed by a point outside `A` is on a mixed cycle, at the last position of
the first half. -/
theorem IsReflection.two_mul_pos_add_one (hr : IsReflection σ μ A) {c : C} (hcA : c ∈ A)
    (hc : σ c ∉ A) : IsMixed σ μ A c ∧ 2 * (pos σ μ A c + 1) = per σ c := by
  have h : IsMixed σ μ A c := hr.exists_origin hcA hc (base_apply σ c)
  refine ⟨h, ?_⟩
  obtain ⟨hb, hA, h₀⟩ := h.origin_spec
  obtain ⟨m, -, hper, hin, -⟩ := hr.exists_half hA h₀
  have hper' : per σ c = 2 * m := by rw [← per_eq_of_base_eq σ hb, hper]
  have h2 := (hr.mem_iff_two_mul_pos_lt h).1 hcA
  by_contra hne
  have h3 : σ^[pos σ μ A c + 1] (origin σ μ A c) ∈ A := hin _ (by omega)
  rw [iterate_succ_apply', h.iterate_pos] at h3
  exact hc h3

/-- Every position less than the length of a mixed cycle is the position of a point of the
cycle. -/
theorem IsMixed.exists_pos_eq {c : C} (h : IsMixed σ μ A c) {k : ℕ} (hk : k < per σ c) :
    ∃ c', base σ c' = base σ c ∧ pos σ μ A c' = k := by
  obtain ⟨hb, -, -⟩ := h.origin_spec
  have hb' : base σ (σ^[k] (origin σ μ A c)) = base σ c := by rw [base_iterate, hb]
  have ho : origin σ μ A (σ^[k] (origin σ μ A c)) = origin σ μ A c := origin_congr hb'
  refine ⟨σ^[k] (origin σ μ A c), hb', ?_⟩
  refine ((isMixed_congr hb').2 h).pos_eq_of_iterate ?_ ?_
  · rwa [per_eq_of_base_eq σ hb']
  · rw [ho]

end Origin

end CuspCycle

end Surface
