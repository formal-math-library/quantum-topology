/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Chords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# Lattice points on the edges of a tetrahedron

A point of order `N` is given by four natural weights of sum `N + 1`, at most two of them not
zero: it is a corner or one of `N` inner places of an edge.  A bijection of the corners moves
points as the affine map of the tetrahedron does.  The points of a face are numbered round its
rim by `NormalSurfaces.Point.key`, and a bijection of the corners keeps the sides of the chords
between them (`NormalSurfaces.Point.sameSide_map_iff`).

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces

/-- A point of order `N` on the edges of a tetrahedron: weights of sum `N + 1` at the four
corners, all zero outside some edge. -/
abbrev Point (N : ℕ) : Type :=
  {w : Fin 4 → ℕ // ∑ i, w i = N + 1 ∧ ∃ a b, ∀ c, c ≠ a → c ≠ b → w c = 0}

namespace Point

variable {N : ℕ}

/-- A weight is at most the sum. -/
theorem le_succ (p : Point N) (c : Fin 4) : p.1 c ≤ N + 1 :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)).trans_eq p.2.1

/-- There are finitely many points. -/
instance instFinite : Finite (Point N) :=
  Finite.of_injective (fun p c => (⟨p.1 c, Nat.lt_succ_of_le (p.le_succ c)⟩ : Fin (N + 2)))
    fun _ _ h => Subtype.ext (funext fun c => congrArg Fin.val (congrFun h c))

/-- The point at the corner `a`. -/
def corner (N : ℕ) (a : Fin 4) : Point N :=
  ⟨Pi.single a (N + 1), by simp, a, a, fun c hc _ => Pi.single_eq_of_ne hc _⟩

/-- A point of full weight at a corner is that corner. -/
theorem eq_corner {p : Point N} {a : Fin 4} (h : p.1 a = N + 1) : p = corner N a := by
  refine Subtype.ext (funext fun c => ?_)
  rcases eq_or_ne c a with rfl | hc
  · simp [corner, h]
  · have hs := p.2.1
    rw [← Finset.add_sum_erase _ _ (mem_univ a), h, Nat.add_eq_left] at hs
    rw [(Finset.sum_eq_zero_iff.1 hs) c (Finset.mem_erase.2 ⟨hc, mem_univ c⟩)]
    simp [corner, hc]

/-- An edge has a point of each weight. -/
theorem exists_of_weight {a b : Fin 4} (hab : a ≠ b) {k : ℕ} (hk : k ≤ N + 1) :
    ∃ s : Point N, (∀ c, c ≠ a → c ≠ b → s.1 c = 0) ∧ s.1 b = k := by
  refine ⟨⟨fun c => if c = a then N + 1 - k else if c = b then k else 0, ?_, a, b,
    fun c hca hcb => by simp [hca, hcb]⟩, fun c hca hcb => by simp [hca, hcb], by simp [hab.symm]⟩
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) fun c _ hc => ?_, Finset.sum_pair hab]
  · simp only [if_true, if_neg hab.symm]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    simp [hc.1, hc.2]

/-- The image of a point under a bijection of the corners. -/
def map (σ : Equiv.Perm (Fin 4)) (p : Point N) : Point N :=
  ⟨fun c => p.1 (σ.symm c), by rw [Equiv.sum_comp σ.symm p.1]; exact p.2.1, by
    obtain ⟨a, b, h⟩ := p.2.2
    exact ⟨σ a, σ b, fun c ha hb =>
      h _ (fun e => ha (by simp [← e])) (fun e => hb (by simp [← e]))⟩⟩

/-- The weight of the image at the image of a corner. -/
@[simp]
theorem map_apply (σ : Equiv.Perm (Fin 4)) (p : Point N) (c : Fin 4) :
    (p.map σ).1 (σ c) = p.1 c := by
  simp [map]

/-- The identity moves no point. -/
@[simp]
theorem map_one (p : Point N) : p.map 1 = p := rfl

/-- Moving by a product is moving twice. -/
theorem map_mul (σ π : Equiv.Perm (Fin 4)) (p : Point N) : p.map (σ * π) = (p.map π).map σ := rfl

/-- The inverse bijection moves a point back. -/
@[simp]
theorem map_inv_map (σ : Equiv.Perm (Fin 4)) (p : Point N) : (p.map σ).map σ⁻¹ = p :=
  Subtype.ext (funext fun c => by simp [map, Equiv.Perm.inv_def])

/-- A bijection of the corners moves different points to different points. -/
theorem map_injective (σ : Equiv.Perm (Fin 4)) : Function.Injective (map (N := N) σ) :=
  Function.LeftInverse.injective (g := map σ⁻¹) (map_inv_map σ)

/-- The point lies on the face opposite the corner `a`. -/
def OnFace (a : Fin 4) (p : Point N) : Prop :=
  p.1 a = 0

/-- A bijection carries the points of a face to those of the image face. -/
theorem onFace_map_iff {σ : Equiv.Perm (Fin 4)} {a : Fin 4} {p : Point N} :
    (p.map σ).OnFace (σ a) ↔ p.OnFace a := by
  simp [OnFace]

/-- The two points are neighbours on one edge. -/
def Adj (p q : Point N) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ q.1 c = 0) ∧ q.1 a + 1 = p.1 a ∧
    p.1 b + 1 = q.1 b

/-- Being neighbours is symmetric. -/
theorem Adj.symm {p q : Point N} (h : p.Adj q) : q.Adj p := by
  obtain ⟨a, b, hab, h0, ha, hb⟩ := h
  exact ⟨b, a, hab.symm, fun c hb ha => (h0 c ha hb).symm, hb, ha⟩

/-- A bijection of the corners keeps neighbours. -/
theorem Adj.map (σ : Equiv.Perm (Fin 4)) {p q : Point N} (h : p.Adj q) :
    (p.map σ).Adj (q.map σ) := by
  obtain ⟨a, b, hab, h0, ha, hb⟩ := h
  refine ⟨σ a, σ b, σ.injective.ne hab, fun c hca hcb => ?_, by simpa using ha, by simpa using hb⟩
  exact h0 _ (fun e => hca (by simp [← e])) (fun e => hcb (by simp [← e]))

/-- `q` lies between `p` and `r` on one edge, the ends included. -/
def Between (p q r : Point N) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ q.1 c = 0 ∧ r.1 c = 0) ∧
    p.1 b ≤ q.1 b ∧ q.1 b ≤ r.1 b

/-- The number of a triple of weights round a triangle, `M` being their sum. -/
def rimNumber (M : ℕ) (u : Fin 3 → ℕ) : ℕ :=
  if u 2 = 0 then u 1 else if u 0 = 0 then M + u 2 else 2 * M + u 0

/-- The number of a point round the rim of the face opposite `a`. -/
def key (a : Fin 4) (p : Point N) : ℕ :=
  rimNumber (N + 1) fun i => p.1 (a.succAbove i)

/-- On a face the three weights have sum `N + 1` and one of them is zero. -/
theorem OnFace.weights {a : Fin 4} {p : Point N} (h : p.OnFace a) :
    p.1 (a.succAbove 0) + p.1 (a.succAbove 1) + p.1 (a.succAbove 2) = N + 1 ∧
      (p.1 (a.succAbove 0) = 0 ∨ p.1 (a.succAbove 1) = 0 ∨ p.1 (a.succAbove 2) = 0) := by
  constructor
  · have := p.2.1
    rw [Fin.sum_univ_succAbove _ a, h, zero_add, Fin.sum_univ_three] at this
    exact this
  · obtain ⟨x, y, hxy⟩ := p.2.2
    have key : ∀ a x y : Fin 4, ∃ i : Fin 3, a.succAbove i ≠ x ∧ a.succAbove i ≠ y := by decide
    obtain ⟨i, hi, hi'⟩ := key a x y
    have := hxy _ hi hi'
    match i with
    | 0 => exact Or.inl this
    | 1 => exact Or.inr (Or.inl this)
    | 2 => exact Or.inr (Or.inr this)

/-- The numbers round a rim are below `3 (N + 1)`. -/
theorem key_lt {a : Fin 4} {p : Point N} (h : p.OnFace a) : p.key a < 3 * (N + 1) := by
  obtain ⟨h1, h2⟩ := h.weights
  simp only [key, rimNumber]
  split_ifs <;> omega

/-- The number determines the point of the face. -/
theorem key_injective {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : p.key a = q.key a) : p = q := by
  obtain ⟨p1, p2⟩ := hp.weights
  obtain ⟨q1, q2⟩ := hq.weights
  have : ∀ i, p.1 (a.succAbove i) = q.1 (a.succAbove i) := by
    simp only [key, rimNumber] at h
    intro i
    match i with
    | 0 | 1 | 2 => split_ifs at h <;> omega
  refine Subtype.ext (funext fun c => ?_)
  rcases eq_or_ne c a with rfl | hc
  · exact hp.trans hq.symm
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hc
    exact this i

/-- Every number below `3 (N + 1)` is the number of a point of the face. -/
theorem exists_key_eq (a : Fin 4) {k : ℕ} (hk : k < 3 * (N + 1)) :
    ∃ p : Point N, p.OnFace a ∧ p.key a = k := by
  obtain ⟨u, hsum, hz, hu⟩ : ∃ u : Fin 3 → ℕ, u 0 + u 1 + u 2 = N + 1 ∧
      (∃ i, u i = 0) ∧ rimNumber (N + 1) u = k := by
    rcases le_or_gt k (N + 1) with h | h
    · exact ⟨![N + 1 - k, k, 0], by simp; omega, ⟨2, rfl⟩, by simp [rimNumber]⟩
    rcases le_or_gt k (2 * (N + 1)) with h' | h'
    · exact ⟨![0, 2 * (N + 1) - k, k - (N + 1)], by simp; omega, ⟨0, rfl⟩, by
        simp [rimNumber]; split_ifs <;> omega⟩
    · exact ⟨![k - 2 * (N + 1), 0, 3 * (N + 1) - k], by simp; omega, ⟨1, rfl⟩, by
        simp only [rimNumber]
        rw [if_neg (by simp; omega), if_neg (by simp; omega)]
        simp; omega⟩
  obtain ⟨i, hi⟩ := hz
  have key : ∀ (a : Fin 4) (i : Fin 3), ∃ x y : Fin 4, ∀ c, c ≠ x → c ≠ y →
      c = a ∨ c = a.succAbove i := by decide
  obtain ⟨x, y, hxy⟩ := key a i
  refine ⟨⟨a.insertNth 0 u, ?_, x, y, fun c hcx hcy => ?_⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove _ a]
    simpa [Fin.sum_univ_three] using hsum
  · rcases hxy c hcx hcy with rfl | rfl <;> simp [hi]
  · simp [OnFace]
  · simp [Point.key, hu]

/-- Neighbours on a face have successive numbers. -/
theorem key_of_adj {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : p.Adj q) : q.key a = p.key a + 1 ∨ p.key a = q.key a + 1 ∨
      (p.key a = 0 ∧ q.key a + 1 = 3 * (N + 1)) ∨ (q.key a = 0 ∧ p.key a + 1 = 3 * (N + 1)) := by
  obtain ⟨p1, p2⟩ := hp.weights
  obtain ⟨q1, q2⟩ := hq.weights
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := h
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := x) (y := a)
    (fun e => by rw [e, hp] at hx; omega)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := y) (y := a)
    (fun e => by rw [e, hq] at hy; omega)
  have hij : i ≠ j := fun e => hxy (congrArg _ e)
  have h0' : ∀ k, k ≠ i → k ≠ j → p.1 (a.succAbove k) = 0 ∧ q.1 (a.succAbove k) = 0 :=
    fun k hi hj => h0 _ (Fin.succAbove_right_injective.ne hi) (Fin.succAbove_right_injective.ne hj)
  have k0 := h0' 0
  have k1 := h0' 1
  have k2 := h0' 2
  simp only [key, rimNumber]
  fin_cases i <;> fin_cases j <;> simp at hij k0 k1 k2 hx hy ⊢ <;> split_ifs <;> omega

/-- Points with successive numbers, or with the first and the last, are neighbours. -/
theorem adj_of_key {a : Fin 4} {p q : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (h : q.key a = p.key a + 1 ∨ (p.key a = 0 ∧ q.key a + 1 = 3 * (N + 1))) : p.Adj q := by
  obtain ⟨p1, p2⟩ := hp.weights
  obtain ⟨q1, q2⟩ := hq.weights
  have hc : ∀ (i : Fin 3) c, c ≠ a → c ≠ a.succAbove i →
      ∃ j, j ≠ i ∧ c = a.succAbove j := by
    intro i c hc hci
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
    exact ⟨j, fun e => hci (congrArg _ e), rfl⟩
  have fwd : ∀ i j : Fin 3, i ≠ j →
      (∀ k, k ≠ i → k ≠ j → p.1 (a.succAbove k) = 0 ∧ q.1 (a.succAbove k) = 0) →
      q.1 (a.succAbove i) + 1 = p.1 (a.succAbove i) →
      p.1 (a.succAbove j) + 1 = q.1 (a.succAbove j) → p.Adj q := by
    intro i j hij hk hi hj
    refine ⟨_, _, Fin.succAbove_right_injective.ne hij, fun c hci hcj => ?_, hi, hj⟩
    rcases eq_or_ne c a with rfl | hca
    · exact ⟨hp, hq⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hca
      exact hk k (fun e => hci (congrArg _ e)) (fun e => hcj (congrArg _ e))
  simp only [key, rimNumber] at h
  by_cases e2 : p.1 (a.succAbove 2) = 0 ∧ q.1 (a.succAbove 2) = 0
  · refine fwd 0 1 (by decide) (fun k h0 h1 => ?_) ?_ ?_
    · match k with
      | 0 => exact absurd rfl h0
      | 1 => exact absurd rfl h1
      | 2 => exact e2
    all_goals split_ifs at h <;> omega
  by_cases e0 : p.1 (a.succAbove 0) = 0 ∧ q.1 (a.succAbove 0) = 0
  · refine fwd 1 2 (by decide) (fun k h1 h2 => ?_) ?_ ?_
    · match k with
      | 0 => exact e0
      | 1 => exact absurd rfl h1
      | 2 => exact absurd rfl h2
    all_goals split_ifs at h <;> omega
  · have e1 : p.1 (a.succAbove 1) = 0 ∧ q.1 (a.succAbove 1) = 0 := by
      constructor <;> split_ifs at h <;> omega
    by_cases hz : q.key a + 1 = 3 * (N + 1) ∧ p.key a = 0
    · refine fwd 0 2 (by decide) (fun k h0 h2 => ?_) ?_ ?_
      · match k with
        | 0 => exact absurd rfl h0
        | 1 => exact e1
        | 2 => exact absurd rfl h2
      all_goals simp only [key, rimNumber] at hz; split_ifs at h hz <;> omega
    · refine fwd 2 0 (by decide) (fun k h2 h0 => ?_) ?_ ?_
      · match k with
        | 0 => exact absurd rfl h0
        | 1 => exact e1
        | 2 => exact absurd rfl h2
      all_goals simp only [key, rimNumber] at hz; split_ifs at h hz <;> omega

/-- The number of a triple changes by a reflection when two entries are exchanged. -/
theorem rimNumber_swap {M : ℕ} {u : Fin 3 → ℕ} (hs : u 0 + u 1 + u 2 = M)
    (hz : u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0) :
    rimNumber M ![u 1, u 0, u 2] = reflectPlace (3 * M) M (rimNumber M u) ∧
      rimNumber M ![u 2, u 1, u 0] = reflectPlace (3 * M) (2 * M) (rimNumber M u) ∧
      rimNumber M ![u 0, u 2, u 1] = reflectPlace (3 * M) 0 (rimNumber M u) := by
  unfold rimNumber reflectPlace
  rcases eq_or_ne (u 2) 0 with h2 | h2 <;> rcases eq_or_ne (u 0) 0 with h0 | h0 <;>
    rcases eq_or_ne (u 1) 0 with h1 | h1 <;> refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2] <;>
    (try split_ifs) <;> omega

/-- Every arrangement of three things is two exchanges, or one, or none. -/
theorem exists_two_swaps : ∀ π : Equiv.Perm (Fin 3), ∃ π₁ π₂ : Equiv.Perm (Fin 3),
    (π₁ = 1 ∨ π₁ = Equiv.swap 0 1 ∨ π₁ = Equiv.swap 0 2 ∨ π₁ = Equiv.swap 1 2) ∧
      (π₂ = 1 ∨ π₂ = Equiv.swap 0 1 ∨ π₂ = Equiv.swap 0 2 ∨ π₂ = Equiv.swap 1 2) ∧
      π = π₁ * π₂ := by
  decide

/-- An arrangement of the weights of a triangle keeps the sides of the chords. -/
theorem sameSide_rimNumber_comp {M : ℕ} (π : Equiv.Perm (Fin 3)) {u v w z : Fin 3 → ℕ}
    (hu : u 0 + u 1 + u 2 = M ∧ (u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0))
    (hv : v 0 + v 1 + v 2 = M ∧ (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0))
    (hw : w 0 + w 1 + w 2 = M ∧ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0))
    (hz : z 0 + z 1 + z 2 = M ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0)) (hM : 0 < M)
    (huw : rimNumber M u ≠ rimNumber M w) (huz : rimNumber M u ≠ rimNumber M z)
    (hvw : rimNumber M v ≠ rimNumber M w) (hvz : rimNumber M v ≠ rimNumber M z) :
    SameSide (rimNumber M (u ∘ π)) (rimNumber M (v ∘ π)) (rimNumber M (w ∘ π))
        (rimNumber M (z ∘ π)) ↔
      SameSide (rimNumber M u) (rimNumber M v) (rimNumber M w) (rimNumber M z) := by
  -- one exchange, as a reflection
  have step : ∀ π : Equiv.Perm (Fin 3),
      (π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 1 2) →
      (∀ x : Fin 3 → ℕ, x 0 + x 1 + x 2 = M ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) →
        (x ∘ π) 0 + (x ∘ π) 1 + (x ∘ π) 2 = M ∧
          ((x ∘ π) 0 = 0 ∨ (x ∘ π) 1 = 0 ∨ (x ∘ π) 2 = 0)) ∧
      ((∀ x : Fin 3 → ℕ, rimNumber M (x ∘ π) = rimNumber M x) ∨
        ∃ c < 3 * M, ∀ x : Fin 3 → ℕ, x 0 + x 1 + x 2 = M ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) →
          rimNumber M (x ∘ π) = reflectPlace (3 * M) c (rimNumber M x)) := by
    intro π hπ
    have e3 : ∀ x : Fin 3 → ℕ, ∀ π : Equiv.Perm (Fin 3), x ∘ π = ![x (π 0), x (π 1), x (π 2)] :=
      fun x π => funext fun i => by fin_cases i <;> rfl
    rcases hπ with rfl | rfl | rfl | rfl
    · exact ⟨fun x hx => hx, Or.inl fun x => rfl⟩
    · refine ⟨fun x hx => ?_, Or.inr ⟨M, by omega, fun x hx => ?_⟩⟩ <;> rw [e3] <;>
        simp [Equiv.swap_apply_def]
      · omega
      · exact (rimNumber_swap hx.1 hx.2).1
    · refine ⟨fun x hx => ?_, Or.inr ⟨2 * M, by omega, fun x hx => ?_⟩⟩ <;> rw [e3] <;>
        simp [Equiv.swap_apply_def]
      · omega
      · exact (rimNumber_swap hx.1 hx.2).2.1
    · refine ⟨fun x hx => ?_, Or.inr ⟨0, by omega, fun x hx => ?_⟩⟩ <;> rw [e3] <;>
        simp [Equiv.swap_apply_def]
      · omega
      · exact (rimNumber_swap hx.1 hx.2).2.2
  have bound : ∀ x : Fin 3 → ℕ, x 0 + x 1 + x 2 = M ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0) →
      rimNumber M x < 3 * M := by
    intro x hx
    unfold rimNumber
    split_ifs <;> omega
  have one : ∀ π : Equiv.Perm (Fin 3),
      (π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 1 2) →
      ∀ u v w z : Fin 3 → ℕ,
      (u 0 + u 1 + u 2 = M ∧ (u 0 = 0 ∨ u 1 = 0 ∨ u 2 = 0)) →
      (v 0 + v 1 + v 2 = M ∧ (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0)) →
      (w 0 + w 1 + w 2 = M ∧ (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0)) →
      (z 0 + z 1 + z 2 = M ∧ (z 0 = 0 ∨ z 1 = 0 ∨ z 2 = 0)) →
      rimNumber M u ≠ rimNumber M w → rimNumber M u ≠ rimNumber M z →
      rimNumber M v ≠ rimNumber M w → rimNumber M v ≠ rimNumber M z →
      (SameSide (rimNumber M (u ∘ π)) (rimNumber M (v ∘ π)) (rimNumber M (w ∘ π))
          (rimNumber M (z ∘ π)) ↔
        SameSide (rimNumber M u) (rimNumber M v) (rimNumber M w) (rimNumber M z)) := by
    intro π hπ u v w z hu hv hw hz huw huz hvw hvz
    rcases (step π hπ).2 with e | ⟨c, hc, e⟩
    · simp only [e]
    · rw [e u hu, e v hv, e w hw, e z hz]
      exact sameSide_reflectPlace (bound u hu) (bound v hv) (bound w hw) (bound z hz)
        huw huz hvw hvz
  obtain ⟨π₁, π₂, h₁, h₂, rfl⟩ := exists_two_swaps π
  have inj : ∀ x y : Fin 3 → ℕ, (x 0 + x 1 + x 2 = M ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0)) →
      (y 0 + y 1 + y 2 = M ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0)) →
      rimNumber M (x ∘ π₁) = rimNumber M (y ∘ π₁) → rimNumber M x = rimNumber M y := by
    intro x y hx hy h
    rcases (step π₁ h₁).2 with e | ⟨c, hc, e⟩
    · rwa [e, e] at h
    · rw [e x hx, e y hy] at h
      have := bound x hx
      have := bound y hy
      unfold reflectPlace at h
      split_ifs at h <;> omega
  simp only [Equiv.Perm.coe_mul, ← Function.comp_assoc]
  rw [one π₂ h₂ _ _ _ _ ((step π₁ h₁).1 u hu) ((step π₁ h₁).1 v hv) ((step π₁ h₁).1 w hw)
    ((step π₁ h₁).1 z hz) (fun e => huw (inj u w hu hw e)) (fun e => huz (inj u z hu hz e))
    (fun e => hvw (inj v w hv hw e)) (fun e => hvz (inj v z hv hz e))]
  exact one π₁ h₁ u v w z hu hv hw hz huw huz hvw hvz

/-- A bijection of the corners keeps the sides of the chords of a face. -/
theorem sameSide_map_iff {σ : Equiv.Perm (Fin 4)} {a : Fin 4} {p q r s : Point N}
    (hp : p.OnFace a) (hq : q.OnFace a) (hr : r.OnFace a) (hs : s.OnFace a) (hpr : p ≠ r)
    (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    SameSide ((p.map σ).key (σ a)) ((q.map σ).key (σ a)) ((r.map σ).key (σ a))
        ((s.map σ).key (σ a)) ↔
      SameSide (p.key a) (q.key a) (r.key a) (s.key a) := by
  have key' : ∀ (σ : Equiv.Perm (Fin 4)) (a : Fin 4), ∃ π : Equiv.Perm (Fin 3),
      ∀ i, σ (a.succAbove (π i)) = (σ a).succAbove i := by decide
  obtain ⟨π, hπ⟩ := key' σ a
  have e : ∀ x : Point N, (x.map σ).key (σ a) =
      rimNumber (N + 1) ((fun i => x.1 (a.succAbove i)) ∘ π) := fun x => by
    unfold Point.key
    refine congrArg _ (funext fun i => ?_)
    rw [← hπ i, map_apply]
    rfl
  rw [e, e, e, e]
  exact sameSide_rimNumber_comp π hp.weights hq.weights hr.weights hs.weights (Nat.succ_pos N)
    (fun h => hpr (key_injective hp hr h)) (fun h => hps (key_injective hp hs h))
    (fun h => hqr (key_injective hq hr h)) (fun h => hqs (key_injective hq hs h))

end Point

end NormalSurfaces
