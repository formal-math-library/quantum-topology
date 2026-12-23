/-
The slots of points on a circle, and the slots of loops in blocks.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Slots on a circle

Finitely many points of `ℝ` modulo `1`, counted upwards from a cut, have slots; counted downwards
from any other cut the slots are reflected. Loops whose starts all come before the ends, with the
classes in one order on either side and nested in a class, fill blocks, those of a class in
reverse order at the ends.

## Main definitions

* `Manifold3.SeifertIsotopy.circleSlot`: the number of points from the cut to a point.

## Main results

* `Manifold3.SeifertIsotopy.exists_circleSlot_reflect`
* `Manifold3.SeifertIsotopy.exists_block_slots`

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace Manifold3.SeifertIsotopy

variable {ι : Type*} [Fintype ι]

/-- The number of the points `φ` modulo `1` from the cut `c` to the one with the index `x`. -/
noncomputable def circleSlot (φ : ι → ℝ) (c : ℝ) (x : ι) : ℕ :=
  #{y | Int.fract (φ y - c) < Int.fract (φ x - c)}

theorem circleSlot_lt (φ : ι → ℝ) (c : ℝ) (x : ι) : circleSlot φ c x < Fintype.card ι :=
  Finset.card_lt_univ_of_notMem (x := x) (by simp)

theorem injective_circleSlot {φ : ι → ℝ} {c : ℝ}
    (h : Function.Injective fun x => Int.fract (φ x - c)) :
    Function.Injective (circleSlot φ c) := by
  intro x y e
  by_contra hne
  have key : ∀ {a b : ι}, Int.fract (φ a - c) < Int.fract (φ b - c) →
      circleSlot φ c a < circleSlot φ c b := fun {a b} hab =>
    card_lt_card ⟨fun z hz => by simp at hz ⊢; exact hz.trans hab,
      fun hsub => by simpa using hsub (show a ∈ _ by simpa using hab)⟩
  rcases lt_trichotomy (Int.fract (φ x - c)) (Int.fract (φ y - c)) with g | g | g
  exacts [(key g).ne e, hne (h g), (key g).ne' e]

/-- **Counted downwards** the slots are reflected. -/
theorem exists_circleSlot_reflect {φ ψ : ι → ℝ} (c c' : ℝ)
    (h : Function.Injective fun x => Int.fract (φ x - c))
    (hψ : ∀ x, ∃ n : ℤ, ψ x = -φ x + n) :
    ∃ k, ∀ x, circleSlot φ c x + circleSlot ψ c' x + 1 = k ∨
      circleSlot φ c x + circleSlot ψ c' x + 1 = k + Fintype.card ι := by
  classical
  set u : ι → ℝ := fun x => Int.fract (φ x - c) with hu
  set d : ℝ := Int.fract (-c - c') with hd
  have hv : ∀ x, Int.fract (ψ x - c') = if u x ≤ d then d - u x else d - u x + 1 := fun x => by
    obtain ⟨n, hn⟩ := hψ x
    have e : ψ x - c' = d - u x + (n + ⌊-c - c'⌋ - ⌊φ x - c⌋ : ℤ) := by
      rw [hn, hd, hu]
      simp only [Int.fract]
      push_cast
      ring
    rw [e, Int.fract_add_intCast]
    have h1 := Int.fract_nonneg (φ x - c)
    have h2 := Int.fract_lt_one (φ x - c)
    have h3 := Int.fract_nonneg (-c - c')
    have h4 := Int.fract_lt_one (-c - c')
    split_ifs with g
    · exact Int.fract_eq_self.2 ⟨by linarith, by simp only [hu, hd] at *; linarith⟩
    · refine Int.fract_eq_iff.2 ⟨?_, ?_, -1, by push_cast; ring⟩ <;>
        simp only [hu, hd] at * <;> linarith
  refine ⟨#{y | u y ≤ d}, fun x => ?_⟩
  have h1 : circleSlot φ c x + #{y | u x < u y} + 1 = Fintype.card ι := by
    rw [circleSlot, ← card_univ, ← card_erase_add_one (mem_univ x), ← card_union_of_disjoint
      (disjoint_filter.2 fun y _ g g' => lt_asymm g g')]
    congr 2
    ext y
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun g e => by subst e; simp at g, fun g => (lt_or_gt_of_ne fun e => g (h e))⟩
  by_cases hx : u x ≤ d
  · left
    have hs : circleSlot ψ c' x = #{y | u x < u y ∧ u y ≤ d} := by
      refine congrArg card (filter_congr fun y _ => ?_)
      have h2 := Int.fract_lt_one (φ y - c)
      have h3 := Int.fract_nonneg (φ x - c)
      simp only [hv, if_pos hx]
      split_ifs with g
      · exact ⟨fun l => ⟨by linarith, g⟩, fun l => by linarith [l.1]⟩
      · refine ⟨fun l => ?_, fun l => absurd l.2 g⟩
        simp only [hu] at *
        linarith
    have hk : #{y | u y ≤ d} = #{y | u y ≤ u x} + #{y | u x < u y ∧ u y ≤ d} := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ g g' => g'.1.not_ge g)]
      congr 1
      ext y
      simp only [mem_union, mem_filter, mem_univ, true_and]
      exact ⟨fun g => (le_or_gt (u y) (u x)).imp_right fun l => ⟨l, g⟩,
        fun g => g.elim (fun l => l.trans hx) fun l => l.2⟩
    have hle : #{y | u y ≤ u x} = circleSlot φ c x + 1 := by
      rw [circleSlot, ← card_insert_of_notMem (s := ({y | u y < u x} : Finset ι)) (a := x)
        (by simp)]
      congr 1
      ext y
      simp only [mem_insert, mem_filter, mem_univ, true_and, hu]
      exact ⟨fun g => g.eq_or_lt.imp_left fun e => h e,
        fun g => g.elim (fun e => e ▸ le_rfl) le_of_lt⟩
    omega
  · right
    have hs : circleSlot ψ c' x = #{y | u y ≤ d} + #{y | u x < u y} := by
      rw [circleSlot, ← card_union_of_disjoint
        (disjoint_filter.2 fun y _ g g' => hx (g'.le.trans g))]
      congr 1
      ext y
      have h2 := Int.fract_nonneg (φ y - c)
      have h3 := Int.fract_lt_one (φ x - c)
      simp only [mem_union, mem_filter, mem_univ, true_and, hv, if_neg hx]
      split_ifs with g
      · refine ⟨fun _ => .inl g, fun _ => ?_⟩
        simp only [hu] at *
        linarith
      · exact ⟨fun l => .inr (by linarith), fun l => l.elim (fun l => absurd l g)
          fun l => by linarith⟩
    omega

variable {P : Type*} [Fintype P]

open Classical in
/-- **Loops in blocks.** If the starts come before the ends, both in the order of the classes,
and the loops of a class are nested, then from a cut the class `cls p` has `#{cls = cls p}` slots
after those of the lower classes, at the starts in their order and at the ends in reverse. -/
theorem exists_block_slots {φ : ι → ℝ} (hφ : Function.Injective fun x => Int.fract (φ x))
    {s t : P → ι} (hst : Function.Bijective (Sum.elim s t)) {a b : P → ℝ} (cls : P → ℕ)
    (ha : ∀ p, ∃ n : ℤ, φ (s p) = a p + n) (hb : ∀ p, ∃ n : ℤ, φ (t p) = b p + n)
    (hab : ∀ p q, a p < b q ∧ b q < a p + 1)
    (hca : ∀ p q, a p < a q → cls p ≤ cls q) (hcb : ∀ p q, b p < b q → cls p ≤ cls q)
    (hnest : ∀ p q, cls p = cls q → a p < a q → b q < b p) :
    ∃ c : ℝ, (Function.Injective fun x => Int.fract (φ x - c)) ∧ ∀ p,
      ∃ i < #{q | cls q = cls p}, circleSlot φ c (s p) = #{q | cls q < cls p} + i ∧
        circleSlot φ c (t p) + i + 1 =
          Fintype.card P + #{q | cls q < cls p} + #{q | cls q = cls p} := by
  have hinjA : Function.Injective a := fun p q e => by
    obtain ⟨m, hm⟩ := ha p
    obtain ⟨n, hn⟩ := ha q
    exact (hst.injective (a₁ := .inl p) (a₂ := .inl q)
      (hφ (by simp only [Sum.elim_inl, hm, hn, e, Int.fract_add_intCast]))) |> Sum.inl.inj
  have hinjB : Function.Injective b := fun p q e => by
    obtain ⟨m, hm⟩ := hb p
    obtain ⟨n, hn⟩ := hb q
    exact (hst.injective (a₁ := .inr p) (a₂ := .inr q)
      (hφ (by simp only [Sum.elim_inr, hm, hn, e, Int.fract_add_intCast]))) |> Sum.inr.inj
  have hinj : ∀ c, Function.Injective fun x => Int.fract (φ x - c) := fun c x y e => hφ (by
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e
    exact Int.fract_eq_fract.2 ⟨n, by linarith⟩)
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨0, hinj 0, fun p => isEmptyElim p⟩
  obtain ⟨p₀, -, hp₀⟩ := univ.exists_min_image a univ_nonempty
  replace hp₀ : ∀ q, a p₀ ≤ a q := fun q => hp₀ q (mem_univ q)
  refine ⟨a p₀, hinj _, fun p => ?_⟩
  -- the points above the cut
  have hfa : ∀ q, Int.fract (φ (s q) - a p₀) = a q - a p₀ := fun q => by
    obtain ⟨n, hn⟩ := ha q
    rw [hn, show a q + n - a p₀ = a q - a p₀ + n by ring, Int.fract_add_intCast]
    exact Int.fract_eq_self.2 ⟨by linarith [hp₀ q], by linarith [(hab q q).1, (hab p₀ q).2]⟩
  have hfb : ∀ q, Int.fract (φ (t q) - a p₀) = b q - a p₀ := fun q => by
    obtain ⟨n, hn⟩ := hb q
    rw [hn, show b q + n - a p₀ = b q - a p₀ + n by ring, Int.fract_add_intCast]
    exact Int.fract_eq_self.2 ⟨by linarith [(hab p₀ q).1], by linarith [(hab p₀ q).2]⟩
  set f := Equiv.ofBijective _ hst
  have hcard : ∀ (Q : ι → Prop) [DecidablePred Q],
      #{y | Q y} = #{q | Q (s q)} + #{q | Q (t q)} := fun Q _ => by
    rw [← card_disjSum]
    refine (card_bij' (fun z _ => f z) (fun y _ => f.symm y) ?_ ?_ (fun z _ => f.symm_apply_apply z)
      fun y _ => f.apply_symm_apply y).symm
    · intro z hz
      rcases z with q | q <;> simp [f] at hz ⊢ <;> exact hz
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases hz : f.symm y with q | q <;>
        (rw [Equiv.symm_apply_eq] at hz; subst hz; simpa [f] using hy)
  -- the places in the classes
  have hlow : ∀ (e : P → ℝ), Function.Injective e → (∀ p q, e p < e q → cls p ≤ cls q) →
      #{q | e q < e p} = #{q | cls q < cls p} + #{q | cls q = cls p ∧ e q < e p} := by
    intro e he hmono
    rw [← card_union_of_disjoint (disjoint_filter.2 fun q _ g g' => g.ne g'.1)]
    congr 1
    ext q
    simp only [mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun g => (hmono q p g).lt_or_eq.imp_right fun l => ⟨l, g⟩, ?_⟩
    rintro (g | g)
    · rcases lt_trichotomy (e q) (e p) with l | l | l
      exacts [l, absurd (he l ▸ g) (lt_irrefl _), absurd (hmono p q l) g.not_ge]
    · exact g.2
  have hsplit : #{q | cls q = cls p ∧ a q < a p} + #{q | cls q = cls p ∧ b q < b p} + 1 =
      #{q | cls q = cls p} := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun q _ g g' =>
      lt_asymm (hnest q p g.1 g.2) g'.2), ← card_insert_of_notMem (a := p) (by simp)]
    congr 1
    ext q
    simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and]
    refine ⟨fun g => g.elim (fun e => e ▸ rfl) fun g => g.elim (·.1) (·.1), fun g => ?_⟩
    rcases lt_trichotomy (a q) (a p) with l | l | l
    exacts [.inr (.inl ⟨g, l⟩), .inl (hinjA l), .inr (.inr ⟨g, hnest p q g.symm l⟩)]
  refine ⟨#{q | cls q = cls p ∧ a q < a p}, by omega, ?_, ?_⟩
  · rw [circleSlot, hcard, ← hlow a hinjA hca]
    simp only [hfa, hfb, sub_lt_sub_iff_right]
    rw [filter_eq_empty_iff.2 (fun q _ => (hab p q).1.not_gt), card_empty, add_zero]
  · rw [circleSlot, hcard]
    simp only [hfa, hfb, sub_lt_sub_iff_right]
    rw [filter_true_of_mem (fun q _ => (hab q p).1), card_univ, hlow b hinjB hcb]
    omega

end Manifold3.SeifertIsotopy
