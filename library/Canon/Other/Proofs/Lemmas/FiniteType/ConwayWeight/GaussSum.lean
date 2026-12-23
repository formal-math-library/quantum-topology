import Canon.Other.Proofs.Lemmas.FiniteType.ConwayWeight.Interlacement
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The signed count of balanced markings

A marking of chords colours the arcs between the ends by the parity of the marked ends before
them. Among the balanced markings of a set of chords the sign given by the colours at the first
ends and by the crossings of marked chords is a character, trivial only when the set is regular.

For the second claim the arcs of one colour are permuted by going on to the next end and jumping
to its partner. The inversions of one cycle of this permutation count the exponent of the sign of
the boundary of the cycle, and the sign of a cycle makes it odd.
-/

open Finset

namespace Canon.FiniteType

variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- The exponent of the sign of a marking: the colours after the first ends of the chords in `J`
and the pairs of crossing marked chords. -/
def markingForm (pos : α × Bool → β) (J : Finset α) (p : α → ZMod 2) : ZMod 2 :=
  ∑ a ∈ J, markingColour pos p (pos (a, false)) +
    ∑ q : α × α with pos (q.1, false) < pos (q.2, false) ∧ pos (q.2, false) < pos (q.1, true) ∧
      pos (q.1, true) < pos (q.2, true), p q.1 * p q.2

variable {pos : α × Bool → β}

/-- The colour after the second end differs from that after the first by the marking of the chord
and the marked chords interlacing it. -/
theorem markingColour_second_end (hinj : Function.Injective pos) (p : α → ZMod 2) (a : α)
    [DecidablePred (Interlaced pos a)] :
    markingColour pos p (pos (a, true)) =
      markingColour pos p (pos (a, false)) + ∑ b with Interlaced pos a b, p b + p a := by
  linear_combination markingColour_add_other_end hinj p a -
    CharTwo.add_self_eq_zero (markingColour pos p (pos (a, false)))

/-- Sums over interlaced chords run over the crossings in both orders. -/
theorem sum_interlaced_eq_sum_crossing (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) (f g : α → ZMod 2)
    [∀ a, DecidablePred (Interlaced pos a)] :
    ∑ a, f a * ∑ b with Interlaced pos a b, g b =
      ∑ a, ∑ b, if pos (a, false) < pos (b, false) ∧ pos (b, false) < pos (a, true) ∧
        pos (a, true) < pos (b, true) then f a * g b + g a * f b else 0 := by
  have h : ∀ a b, (if Interlaced pos a b then f a * g b else 0) =
      (if pos (a, false) < pos (b, false) ∧ pos (b, false) < pos (a, true) ∧
        pos (a, true) < pos (b, true) then f a * g b else 0) +
      (if pos (b, false) < pos (a, false) ∧ pos (a, false) < pos (b, true) ∧
        pos (b, true) < pos (a, true) then f a * g b else 0) := fun a b => by
    rcases eq_or_ne a b with rfl | hab
    · simp [not_interlaced_self]
    have hne : ∀ i j, pos (a, i) ≠ pos (b, j) := fun i j e => hab (congrArg Prod.fst (hinj e))
    have := hlt a
    have := hlt b
    have := hne false false
    have := hne false true
    have := hne true false
    have := hne true true
    simp only [Interlaced]
    split_ifs <;> grind
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if pos (b, false) < pos (a, false) ∧ _ then _ else _)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [mul_comm (f b)]

theorem IsBalanced.add {J : Finset α} {p q : α → ZMod 2} (hp : IsBalanced pos J p)
    (hq : IsBalanced pos J q) : IsBalanced pos J (p + q) :=
  ⟨fun a ha => by simp [hp.1 a ha, hq.1 a ha],
    fun a ha => by simp [Finset.sum_add_distrib, hp.2 a ha, hq.2 a ha]⟩

/-- Against a balanced marking a marking of `J` counts evenly many interlacements. -/
theorem IsBalanced.sum_mul_interlaced {J : Finset α} {q : α → ZMod 2}
    (hq : IsBalanced pos J q) {f : α → ZMod 2} (hf : ∀ a ∉ J, f a = 0)
    [∀ a, DecidablePred (Interlaced pos a)] :
    ∑ a, f a * ∑ b with Interlaced pos a b, q b = 0 :=
  Finset.sum_eq_zero fun a _ => by
    by_cases ha : a ∈ J
    · convert mul_zero (f a) using 2
      convert hq.2 a ha
    · rw [hf a ha, zero_mul]

/-- On balanced markings the exponent of the sign is additive. -/
theorem markingForm_add (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) {J : Finset α} {p q : α → ZMod 2}
    (hp : IsBalanced pos J p) (hq : IsBalanced pos J q) :
    markingForm pos J (p + q) = markingForm pos J p + markingForm pos J q := by
  classical
  have h := hq.sum_mul_interlaced (f := p) hp.1
  rw [sum_interlaced_eq_sum_crossing hinj hlt, ← Fintype.sum_prod_type', ← Finset.sum_filter] at h
  simp only [markingForm, markingColour_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib] at h ⊢
  linear_combination h

/-- A product of signs counts its negative factors. -/
theorem prod_ite_neg_one {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∏ i ∈ s, (if P i then 1 else -1 : ℤˣ) = (-1) ^ (∑ i ∈ s, if P i then 0 else 1) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

/-- A cycle on a set of `n` places has `n + 1` inversions modulo two. -/
theorem sum_inversions_of_isCycleOn {N : ℕ} (τ : Equiv.Perm (Fin N)) {A : Finset (Fin N)}
    (hne : A.Nonempty) (hA : τ.IsCycleOn A) :
    ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ τ j < τ i then 1 else 0 : ZMod 2) = A.card + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by have := hne.card_pos; omega⟩
  let o := A.orderIsoOfFin hm
  let σ : Equiv.Perm (Fin (m + 1)) :=
    o.toEquiv.symm.permCongr (τ.subtypePerm fun _ => hA.apply_mem_iff)
  have hsign : Equiv.Perm.sign σ = -(-1) ^ A.card := by
    rw [Equiv.Perm.sign_permCongr]
    rcases (A : Set (Fin N)).subsingleton_or_nontrivial with hs | hs
    · have hone : A.card = 1 :=
        le_antisymm (Finset.card_le_one.2 fun a ha b hb => hs ha hb) hne.card_pos
      have : Subsingleton A := hs.coe_sort
      rw [hone, Subsingleton.elim (τ.subtypePerm fun _ => hA.apply_mem_iff) 1]
      simp
    · rw [(hA.isCycle_subtypePerm hs).sign]
      congr 2
      rw [Finset.eq_univ_of_forall fun x : A =>
        Equiv.Perm.mem_support.2 (ne_of_apply_ne Subtype.val (hA.apply_ne hs x.2)),
        Finset.card_univ]
      simp
  have hσ : ∀ i j, σ i < σ j ↔ τ (o i) < τ (o j) := fun i j => by
    simp [σ, Equiv.permCongr_apply]
  have hpar :
      ((∑ j, ∑ i ∈ Finset.Iio j, if σ i < σ j then 0 else 1 : ℕ) : ZMod 2) = A.card + 1 := by
    have h : (-1 : ℤˣ) ^ (∑ j, ∑ i ∈ Finset.Iio j, if σ i < σ j then 0 else 1 : ℕ) =
        (-1) ^ (A.card + 1) := by
      rw [pow_succ, mul_neg_one, ← hsign, σ.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j _ => (prod_ite_neg_one _ _).symm
    rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two _ (A.card + 1)] at h
    rw [← Nat.cast_one (R := ZMod 2), ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
    revert h
    rcases Nat.mod_two_eq_zero_or_one (∑ j, ∑ i ∈ Finset.Iio j, if σ i < σ j then 0 else 1 : ℕ)
      with e | e <;> rcases Nat.mod_two_eq_zero_or_one (A.card + 1) with e' | e' <;>
      simp [e, e', Units.ext_iff]
  rw [← hpar]
  push_cast
  rw [Finset.sum_comm, ← Finset.sum_coe_sort A, ← o.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort A, ← o.toEquiv.sum_comp, ← Finset.filter_gt_eq_Iio,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt' : (o i : Fin N) < o j ↔ i < j := by simp
  have hne' : σ i = σ j → i = j := fun e => σ.injective e
  simp only [RelIso.coe_fn_toEquiv, hlt', ← hσ]
  split_ifs <;> grind

/-- If `w` colours the arcs, its inversions under exchanging the ends of each chord count the
exponent of the sign and the marked chords. -/
theorem sum_flip_inversions_eq (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) {J : Finset α} {q : α → ZMod 2}
    (hq : IsBalanced pos J q) (w : α × Bool → ZMod 2) (hw : ∀ x, x.1 ∉ J → w x = 0)
    (hqw : ∀ a, q a = w (a, false) + w (a, true))
    (hcol : ∀ a ∈ J, markingColour pos q (pos (a, false)) = w (a, false)) :
    ∑ x, ∑ y, (if pos x < pos y ∧ pos (y.1, !y.2) < pos (x.1, !x.2) then
      w (x.1, !x.2) * w (y.1, !y.2) else 0) = markingForm pos J q + ∑ a, q a := by
  classical
  let G : α → α → ZMod 2 := fun a b => ∑ i, ∑ j,
    if pos (a, i) < pos (b, j) ∧ pos (b, !j) < pos (a, !i) then w (a, !i) * w (b, !j) else 0
  let N : α → α → ZMod 2 := fun a b =>
    if pos (a, false) < pos (b, false) ∧ pos (b, true) < pos (a, true) then q a * q b else 0
  let C : α → α → ZMod 2 := fun a b =>
    if pos (a, false) < pos (b, false) ∧ pos (b, false) < pos (a, true) ∧
      pos (a, true) < pos (b, true) then q a * q b else 0
  have hG : ∀ a b, pos (a, false) < pos (b, false) →
      G a b + G b a = N a b + if pos (a, false) < pos (b, false) ∧
        pos (b, false) < pos (a, true) ∧ pos (a, true) < pos (b, true) then
          w (a, false) * q b + q a * w (b, false) else 0 := fun a b hab => by
    have hne : ∀ i j, pos (a, i) ≠ pos (b, j) := fun i j e =>
      hab.ne (congrArg (fun c => pos (c, false)) (congrArg Prod.fst (hinj e)))
    have ha := hlt a
    have hb := hlt b
    rcases (hne true false).lt_or_gt with d | d
    · have := ha.trans (d.trans hb)
      simp only [G, N, Fintype.sum_bool, Bool.not_true, Bool.not_false, hqw, hab, d, this,
        d.trans hb, hab.not_gt, d.not_gt, this.not_gt, (d.trans hb).not_gt, and_false,
        false_and, if_false, add_zero]
    · rcases (hne true true).lt_or_gt with e | e
      · simp only [G, N, Fintype.sum_bool, Bool.not_true, Bool.not_false, hqw, hab, d, e,
          hab.trans hb, hab.not_gt, d.not_gt, e.not_gt, (hab.trans hb).not_gt, and_self,
          and_false, if_false, if_true, zero_add, add_zero]
        generalize w (a, false) = s
        generalize w (a, true) = t
        generalize w (b, false) = u
        generalize w (b, true) = v
        revert s t u v
        decide
      · simp only [G, N, Fintype.sum_bool, Bool.not_true, Bool.not_false, hqw, hab, d, e,
          hab.trans hb, hab.not_gt, d.not_gt, e.not_gt, (hab.trans hb).not_gt, and_self,
          and_false, if_false, if_true, zero_add, add_zero]
        ring
  have hdiag : ∀ a, G a a = w (a, false) + q a * w (a, false) := fun a => by
    simp only [G, Fintype.sum_bool, Bool.not_true, Bool.not_false, hqw]
    simp only [lt_self_iff_false, if_false, hlt a, and_self, if_true,
      (hlt a).not_gt, zero_add, add_zero]
    generalize w (a, false) = s
    generalize w (a, true) = t
    revert s t
    decide
  have hsum : ∑ a, ∑ b, G a b = ∑ a, G a a + ∑ a, ∑ b,
      if pos (a, false) < pos (b, false) then G a b + G b a else 0 := by
    have h : ∀ a b, G a b = (if a = b then G a b else 0) +
        (if pos (a, false) < pos (b, false) then G a b else 0) +
          (if pos (b, false) < pos (a, false) then G a b else 0) := fun a b => by
      rcases eq_or_ne a b with rfl | hab
      · simp
      have : pos (a, false) ≠ pos (b, false) := fun e => hab (congrArg Prod.fst (hinj e))
      split_ifs <;> grind
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if pos (b, false) < pos (a, false) then G a b else 0),
      add_assoc]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun b _ => by
      split_ifs <;> simp)
  have hbal : ∑ a, ∑ b, (if pos (a, false) < pos (b, false) ∧ pos (b, false) < pos (a, true) ∧
      pos (a, true) < pos (b, true) then w (a, false) * q b + q a * w (b, false) else 0) = 0 := by
    rw [← sum_interlaced_eq_sum_crossing hinj hlt]
    exact hq.sum_mul_interlaced fun a ha => hw _ ha
  have hqF : ∑ a, q a * w (a, false) = ∑ a, q a + ∑ a, ∑ b, (N b a + C b a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ J
    swap
    · simp [N, C, hq.1 a ha]
    have h : ∀ b, q a * ((if pos (b, true) ≤ pos (a, false) then q b else 0) +
        if pos (b, false) ≤ pos (a, false) then q b else 0) =
        (if b = a then q a else 0) + (N b a + C b a) := fun b => by
      rcases eq_or_ne b a with rfl | hab
      · simp only [N, C, (hlt b).not_ge, le_refl, if_true, if_false, lt_self_iff_false, false_and,
          zero_add, add_zero]
        generalize q b = s
        revert s
        decide
      have hne : ∀ i j, pos (b, i) ≠ pos (a, j) := fun i j e => hab (congrArg Prod.fst (hinj e))
      have := hlt a
      have := hlt b
      have := hne false false
      have := hne false true
      have := hne true false
      have := hne true true
      simp only [N, C, if_neg hab]
      split_ifs <;> first
        | (exfalso; grind)
        | (generalize q a = s; generalize q b = t; revert s t; decide)
    rw [← hcol a ha, markingColour, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
    simp only [Fintype.sum_bool, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  have hform : markingForm pos J q = ∑ a, w (a, false) + ∑ a, ∑ b, C a b := by
    rw [markingForm, Finset.sum_filter, Fintype.sum_prod_type]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [Finset.sum_congr rfl hcol]
    exact Finset.sum_subset (Finset.subset_univ J) fun a _ ha => hw _ ha
  calc
    _ = ∑ a, ∑ b, G a b := by
      simp only [Fintype.sum_prod_type, G]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, w (a, false) + ∑ a, q a * w (a, false) + (∑ a, ∑ b, N a b) := by
      rw [hsum]
      simp only [hdiag, Finset.sum_add_distrib]
      refine congrArg _ ?_
      have h : ∀ a b, (if pos (a, false) < pos (b, false) then G a b + G b a else 0) =
          N a b + if pos (a, false) < pos (b, false) ∧ pos (b, false) < pos (a, true) ∧
            pos (a, true) < pos (b, true) then w (a, false) * q b + q a * w (b, false) else 0 :=
        fun a b => by
          by_cases hab : pos (a, false) < pos (b, false)
          · rw [if_pos hab, hG a b hab]
          · simp [N, hab]
      simp only [h, Finset.sum_add_distrib, hbal, add_zero]
    _ = _ := by
      rw [hqF, hform, Finset.sum_comm (f := fun a b => N b a + C b a)]
      simp only [Finset.sum_add_distrib]
      linear_combination CharTwo.add_self_eq_zero (∑ a, ∑ b, N a b)

section Enumeration

variable {J : Finset α} {n : ℕ} {y : Fin (n + 1) → α × Bool}
  (hy : StrictMono (pos ∘ y)) (hJ : ∀ x, x.1 ∈ J ↔ x ∈ Set.range y)

include hy hJ

/-- Sums of what the chords in `J` carry run over the enumerated ends. -/
theorem sum_eq_sum_ends {M : Type*} [AddCommMonoid M] (g : α × Bool → M)
    (hg : ∀ x, x.1 ∉ J → g x = 0) : ∑ x, g x = ∑ i, g (y i) :=
  (Fintype.sum_of_injective y (hy.injective.of_comp) (fun i => g (y i)) g
    (fun x hx => hg x fun h => hx ((hJ x).1 h)) fun _ => rfl).symm

/-- The colour after an enumerated end sums the marks of the ends up to it. -/
theorem markingColour_enum {r : α → ZMod 2} (hr : ∀ a ∉ J, r a = 0) (i : Fin (n + 1)) :
    markingColour pos r (pos (y i)) = ∑ l, if l ≤ i then r (y l).1 else 0 := by
  rw [markingColour, Finset.sum_filter, sum_eq_sum_ends hy hJ _ fun x hx => by simp [hr _ hx]]
  exact Finset.sum_congr rfl fun l _ => if_congr hy.le_iff_le rfl rfl

/-- After the last end the colour is the one before the first. -/
theorem markingColour_enum_last {r : α → ZMod 2} (hr : ∀ a ∉ J, r a = 0) :
    markingColour pos r (pos (y (Fin.last n))) = 0 := by
  rw [markingColour_enum hy hJ hr]
  simp only [Fin.le_last, if_true]
  rw [← sum_eq_sum_ends hy hJ (fun x => r x.1) fun x hx => hr _ hx, Fintype.sum_prod_type]
  simp [CharTwo.two_eq_zero]

/-- Passing an end changes the colour by its mark. -/
theorem markingColour_enum_add_one {r : α → ZMod 2} (hr : ∀ a ∉ J, r a = 0) (i : Fin (n + 1)) :
    markingColour pos r (pos (y (i + 1))) = markingColour pos r (pos (y i)) + r (y (i + 1)).1 := by
  induction i using Fin.lastCases with
  | last =>
    rw [markingColour_enum_last hy hJ hr, Fin.last_add_one, markingColour_enum hy hJ hr, zero_add,
      Finset.sum_eq_single 0 (fun l _ hl => if_neg fun h => hl (by grind)) (by simp),
      if_pos le_rfl]
  | cast i =>
    simp only [Fin.coeSucc_eq_succ, markingColour_enum hy hJ hr]
    rw [← (Finset.sum_ite_eq' Finset.univ i.succ fun l => r (y l).1).trans
      (if_pos (Finset.mem_univ _)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : l ≤ i.succ ↔ l ≤ i.castSucc ∨ l = i.succ := by grind
    have : ¬i.succ ≤ i.castSucc := by grind
    split_ifs <;> grind

/-- Along `A`, a set of arcs without the last one that is mapped to itself by going on to the next
end and jumping to its partner, the inversions of exchanging partners are those of that map. -/
theorem sum_flip_inversions_enum {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : ∀ i, y (τ i) = ((y (i + 1)).1, !(y (i + 1)).2)) {A : Finset (Fin (n + 1))}
    (hA : ∀ i, τ i ∈ A ↔ i ∈ A) (hlast : Fin.last n ∉ A) {w : α × Bool → ZMod 2}
    (hw : ∀ x, x.1 ∉ J → w x = 0) (hwy : ∀ i, w (y i) = if i ∈ A then 1 else 0) :
    ∑ x, ∑ z, (if pos x < pos z ∧ pos (z.1, !z.2) < pos (x.1, !x.2) then
      w (x.1, !x.2) * w (z.1, !z.2) else 0) =
      ∑ i ∈ A, ∑ j ∈ A, if i < j ∧ τ j < τ i then 1 else 0 := by
  have hsum : ∀ g : α × Bool → ZMod 2, (∀ x, x.1 ∉ J → g x = 0) →
      ∑ x, g x = ∑ i, g (y (i + 1)) := fun g hg => by
    rw [sum_eq_sum_ends hy hJ g hg]
    exact (Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 1))) fun i => g (y i)).symm
  have hlt' : ∀ i j, pos (y i) < pos (y j) ↔ i < j := fun i j => hy.lt_iff_lt
  have hsucc : ∀ i j, i ∈ A → j ∈ A → (i + 1 < j + 1 ↔ i < j) := fun i j hi hj => by
    rw [Fin.lt_def, Fin.val_add_one_of_lt (Fin.val_lt_last fun e => hlast (e ▸ hi)),
      Fin.val_add_one_of_lt (Fin.val_lt_last fun e => hlast (e ▸ hj)), add_lt_add_iff_right,
      Fin.val_fin_lt]
  rw [hsum _ fun x hx => Finset.sum_eq_zero fun z _ => by simp [hw (x.1, !x.2) hx]]
  rw [Finset.sum_congr rfl fun i _ => hsum _ fun z hz => by simp [hw (z.1, !z.2) hz]]
  simp only [← hτ, hwy, hA, hlt']
  symm
  rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi =>
    Finset.sum_eq_zero fun j _ => by simp [hi]]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by simp [hj]]
  exact Finset.sum_congr rfl fun j hj => by simp [hi, hj, hsucc i j hi hj]

end Enumeration

/-- The ends of the chords in `J`, enumerated in their order. -/
theorem exists_ends_enumeration (hinj : Function.Injective pos) {J : Finset α} (hJ : J.Nonempty) :
    ∃ (n : ℕ) (y : Fin (n + 1) → α × Bool),
      StrictMono (pos ∘ y) ∧ ∀ x, x.1 ∈ J ↔ x ∈ Set.range y := by
  classical
  let L := {x : α × Bool // x.1 ∈ J}
  let : LinearOrder L := LinearOrder.lift' (fun x => pos x.1) (hinj.comp Subtype.val_injective)
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card L = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h =>
    (Fintype.card_eq_zero_iff.1 h).false ⟨(a, false), ha⟩
  refine ⟨n, fun i => (monoEquivOfFin L hn i).1, fun i j h => (monoEquivOfFin L hn).strictMono h,
    fun x => ⟨fun hx => ⟨(monoEquivOfFin L hn).symm ⟨x, hx⟩, by simp⟩, ?_⟩⟩
  rintro ⟨i, rfl⟩
  exact (monoEquivOfFin L hn i).2

/-- A cycle of going on to the next end and jumping to its partner that avoids the arc before the
first end bounds a balanced marking with odd exponent of the sign. -/
theorem exists_markingForm_eq_one_of_isCycleOn (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) {J : Finset α} {n : ℕ}
    {y : Fin (n + 1) → α × Bool} (hy : StrictMono (pos ∘ y))
    (hJ : ∀ x, x.1 ∈ J ↔ x ∈ Set.range y) {τ : Equiv.Perm (Fin (n + 1))}
    (hτ : ∀ i, y (τ i) = ((y (i + 1)).1, !(y (i + 1)).2)) {A : Finset (Fin (n + 1))}
    (hne : A.Nonempty) (hA : τ.IsCycleOn A) (hlast : Fin.last n ∉ A) :
    ∃ q, IsBalanced pos J q ∧ markingForm pos J q = 1 := by
  classical
  have hmem : ∀ i, τ i ∈ A ↔ i ∈ A := fun i => hA.apply_mem_iff
  obtain ⟨w, hw, hwy⟩ : ∃ w : α × Bool → ZMod 2,
      (∀ x, x.1 ∉ J → w x = 0) ∧ ∀ i, w (y i) = if i ∈ A then 1 else 0 :=
    ⟨fun x => if ∃ i ∈ A, y i = x then 1 else 0,
      fun x hx => if_neg fun ⟨i, _, h⟩ => hx ((hJ x).2 ⟨i, h⟩),
      fun i => if_congr ⟨fun ⟨j, hj, h⟩ => hy.injective.of_comp h ▸ hj, fun h => ⟨i, h, rfl⟩⟩
        rfl rfl⟩
  obtain ⟨q, hqw⟩ : ∃ q : α → ZMod 2, ∀ a, q a = w (a, false) + w (a, true) := ⟨_, fun _ => rfl⟩
  have hq0 : ∀ a ∉ J, q a = 0 := fun a ha => by simp [hqw, hw (a, false) ha, hw (a, true) ha]
  have hqy : ∀ i, q (y (i + 1)).1 = w (y (i + 1)) + w (y i) := fun i => by
    have hτw : w (y (τ i)) = w (y i) := by simp only [hwy, hmem]
    rw [← hτw, hτ, hqw]
    obtain ⟨⟨a, e⟩, hae⟩ : ∃ x, y (i + 1) = x := ⟨_, rfl⟩
    cases e <;> simp [hae, add_comm]
  have hwlast : w (y (Fin.last n)) = 0 := by rw [hwy, if_neg hlast]
  have hcol : ∀ i, markingColour pos q (pos (y i)) = w (y i) := by
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [← Fin.last_add_one n, markingColour_enum_add_one hy hJ hq0,
        markingColour_enum_last hy hJ hq0, hqy, hwlast, zero_add, add_zero]
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ, markingColour_enum_add_one hy hJ hq0, ih, hqy, add_left_comm,
        CharTwo.add_self_eq_zero, add_zero]
  have hcolw : ∀ x : α × Bool, x.1 ∈ J → markingColour pos q (pos x) = w x := fun x hx => by
    obtain ⟨i, rfl⟩ := (hJ x).1 hx
    exact hcol i
  have hq : IsBalanced pos J q := ⟨hq0, fun a ha => by
    have h := markingColour_second_end hinj q a
    rw [hcolw _ ha, hcolw (a, false) ha, hqw] at h
    linear_combination -h - CharTwo.add_self_eq_zero (w (a, false))⟩
  refine ⟨q, hq, ?_⟩
  have hinv := sum_inversions_of_isCycleOn τ hne hA
  rw [← sum_flip_inversions_enum hy hJ hτ hmem hlast hw hwy, sum_flip_inversions_eq hinj hlt hq w
    hw hqw fun a ha => hcolw _ ha] at hinv
  have hcard : ∑ a, q a = A.card :=
    calc ∑ a, q a = ∑ x, w x := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a _ => by rw [hqw, Fintype.sum_bool, add_comm]
      _ = A.card := by simp [sum_eq_sum_ends hy hJ w hw, hwy]
  rw [hcard, add_comm] at hinv
  exact add_left_cancel hinv

/-- If some marking other than zero is balanced, one has an odd exponent of the sign. -/
theorem exists_isBalanced_markingForm_eq_one (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) {J : Finset α} {p : α → ZMod 2}
    (hp : IsBalanced pos J p) (hp0 : p ≠ 0) :
    ∃ q, IsBalanced pos J q ∧ markingForm pos J q = 1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hp0
  have haJ : a₀ ∈ J := by_contra fun h => ha₀ (hp.1 _ h)
  obtain ⟨n, y, hy, hJ⟩ := exists_ends_enumeration hinj ⟨a₀, haJ⟩
  choose g hg using fun i => (hJ ((y (i + 1)).1, !(y (i + 1)).2)).1 ((hJ (y (i + 1))).2 ⟨_, rfl⟩)
  have hginj : Function.Injective g := fun i j e => by
    have h := (hg i).symm.trans ((congrArg y e).trans (hg j))
    rw [Prod.mk.injEq, Bool.not_inj_iff] at h
    exact add_right_cancel (hy.injective.of_comp (Prod.ext h.1 h.2))
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin (n + 1)),
      ∀ i, y (τ i) = ((y (i + 1)).1, !(y (i + 1)).2) :=
    ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj), hg⟩
  have hc : ∀ i, markingColour pos p (pos (y (τ i))) = markingColour pos p (pos (y i)) :=
    fun i => by
    have h := markingColour_enum_add_one hy hJ hp.1 i
    obtain ⟨⟨a, e⟩, hae⟩ : ∃ x, y (i + 1) = x := ⟨_, rfl⟩
    have h₂ := markingColour_second_end hinj p a
    rw [hp.2 a ((hJ (a, e)).2 ⟨_, hae⟩), add_zero] at h₂
    rw [hτ, hae]
    simp only [hae] at h
    cases e
    · simp only [Bool.not_false]
      rw [h₂, h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp only [Bool.not_true]
      rw [h₂] at h
      exact add_right_cancel h
  obtain ⟨k₀, hk₀⟩ : ∃ k, markingColour pos p (pos (y k)) ≠ 0 := by
    by_contra! h
    obtain ⟨i, hi⟩ := (hJ (a₀, false)).1 haJ
    have := markingColour_enum_add_one hy hJ hp.1 (i - 1)
    rw [h, h, zero_add, sub_add_cancel, hi] at this
    exact ha₀ this.symm
  refine exists_markingForm_eq_one_of_isCycleOn hinj hlt hy hJ hτ
    (A := {i | τ.SameCycle k₀ i}) ⟨k₀, by simp [Equiv.Perm.SameCycle.refl]⟩
    ⟨τ.bijOn fun i => by simp, fun i hi j hj =>
      (Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2⟩ fun hl => ?_
  obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hl).2.exists_nat_pow_eq
  refine hk₀ (Eq.trans ?_ (markingColour_enum_last hy hJ hp.1))
  rw [← hk]
  clear hk hl
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]

open scoped Classical in
/-- The balanced markings of `J` counted with their signs. -/
theorem sum_isBalanced_sign (hinj : Function.Injective pos)
    (hlt : ∀ a, pos (a, false) < pos (a, true)) (J : Finset α) :
    ∑ p : α → ZMod 2, (if IsBalanced pos J p then (-1 : ℚ) ^ (markingForm pos J p).val else 0) =
      interlacementWeight pos J := by
  unfold interlacementWeight
  split_ifs with h
  · rw [Finset.sum_eq_single 0 (fun p _ hp => if_neg fun hb => hp (h p hb)) (by simp),
      if_pos (isBalanced_zero pos J)]
    simp [markingForm, markingColour]
  · push Not at h
    obtain ⟨p, hp, hp0⟩ := h
    obtain ⟨q, hq, hq1⟩ := exists_isBalanced_markingForm_eq_one hinj hlt hp hp0
    have hneg : ∀ v : ZMod 2, (-1 : ℚ) ^ (v + 1).val = -(-1) ^ v.val := by
      intro v
      fin_cases v <;> norm_num [ZMod.val] <;> decide
    refine eq_zero_of_neg_eq ?_
    refine (Finset.sum_neg_distrib _).symm.trans
      (Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight q) _))
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : IsBalanced pos J (r + q) ↔ IsBalanced pos J r :=
      ⟨fun h => by
        have he : r + q + q = r := funext fun a => by
          simp [add_assoc, CharTwo.add_self_eq_zero]
        exact he ▸ h.add hq, fun h => h.add hq⟩
    by_cases hb : IsBalanced pos J r
    · rw [if_pos hb, Equiv.coe_addRight, if_pos (hr.2 hb), markingForm_add hinj hlt hb hq, hq1,
        hneg]
    · rw [if_neg hb, Equiv.coe_addRight, if_neg fun h => hb (hr.1 h), neg_zero]

end Canon.FiniteType
